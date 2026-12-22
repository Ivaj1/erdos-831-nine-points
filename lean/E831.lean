import Mathlib

/-!
# Erdős Problem 831: `h 9 ≤ 16`

Nine points in the plane, no three collinear and no four concyclic, whose 84 triples have at most
16 different circumradii.  The definitions of `Triplewise`, `NonTrilinear`, `NoFourConcyclic`,
`InGeneralPosition`, `circleRadii`, `numRadii` and `h` are copied from `formal-conjectures`.
-/

open EuclideanGeometry

namespace Erdos831

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Definitions (from formal-conjectures) -/

def Triplewise' {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

def NonTrilinear (A : Set ℝ²) : Prop :=
  Triplewise' A (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

def circleRadii (P : Set ℝ²) : Set ℝ :=
  (fun s : Sphere ℝ² ↦ s.radius) '' {s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard}

noncomputable def numRadii (P : Set ℝ²) : ℕ :=
  (circleRadii P).ncard

noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset ℝ², P.card = n ∧ InGeneralPosition (P : Set ℝ²) ∧
    numRadii (P : Set ℝ²) = k}

/-! ## Arithmetic in `ℤ[v]`, `v ^ 3 = 18 v - 26` -/

structure Z3 where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Z3
def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : Z3) : Z3 := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def smul (n : ℤ) (x : Z3) : Z3 := ⟨n * x.a, n * x.b, n * x.c⟩
def mul (x y : Z3) : Z3 :=
  ⟨x.a * y.a - 26 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 18 * (x.b * y.c + x.c * y.b) - 26 * (x.c * y.c),
   x.a * y.c + x.b * y.b + x.c * y.a + 18 * (x.c * y.c)⟩
/-- A cofactor: `x * cof x` is an integer. -/
def cof (x : Z3) : Z3 :=
  ⟨(x.a + 18 * x.c) * (x.a + 18 * x.c) - (x.b) * (18 * x.b - 26 * x.c),
   -(x.b * (x.a + 18 * x.c) - x.c * (18 * x.b - 26 * x.c)),
   x.b * x.b - x.c * (x.a + 18 * x.c)⟩
/-- `x` is a nonzero element, witnessed by its cofactor. -/
def nz (x : Z3) : Bool :=
  decide ((mul x (cof x)).a ≠ 0) && decide ((mul x (cof x)).b = 0) &&
    decide ((mul x (cof x)).c = 0)
noncomputable def ev (v : ℝ) (x : Z3) : ℝ := x.a + x.b * v + x.c * v ^ 2

variable {v : ℝ}
lemma ev_add (x y : Z3) : ev v (add x y) = ev v x + ev v y := by
  simp only [ev, add]; push_cast; ring
lemma ev_sub (x y : Z3) : ev v (sub x y) = ev v x - ev v y := by
  simp only [ev, sub]; push_cast; ring
lemma ev_smul (n : ℤ) (x : Z3) : ev v (smul n x) = n * ev v x := by
  simp only [ev, smul]; push_cast; ring
lemma ev_mul (hv : v ^ 3 = 18 * v - 26) (x y : Z3) : ev v (mul x y) = ev v x * ev v y := by
  simp only [ev, mul]; push_cast
  linear_combination (-(x.b * y.c + x.c * y.b : ℝ) - x.c * y.c * v) * hv
lemma ev_ne (hv : v ^ 3 = 18 * v - 26) {x : Z3} (hx : nz x = true) : ev v x ≠ 0 := by
  intro h0
  simp only [nz, Bool.and_eq_true, decide_eq_true_eq] at hx
  have h1 := ev_mul hv x (cof x)
  rw [h0, zero_mul] at h1
  simp only [ev, hx.1.2, hx.2] at h1
  apply hx.1.1
  have : ((mul x (cof x)).a : ℝ) = 0 := by simpa using h1
  exact_mod_cast this
end Z3

open Z3

/-- The nine points, scaled by 36; `(X, Y)` stands for `(X, √3 Y)`. -/
def pt : Fin 9 → Z3 × Z3
  | 0 => (⟨36, 0, 0⟩, ⟨0, 0, 0⟩)
  | 1 => (⟨-18, 0, 0⟩, ⟨18, 0, 0⟩)
  | 2 => (⟨-18, 0, 0⟩, ⟨-18, 0, 0⟩)
  | 3 => (⟨-18, 18, 0⟩, ⟨6, -6, 0⟩)
  | 4 => (⟨0, 0, 0⟩, ⟨-12, 12, 0⟩)
  | 5 => (⟨18, -18, 0⟩, ⟨6, -6, 0⟩)
  | 6 => (⟨44, -4, -4⟩, ⟨-20, 8, 0⟩)
  | 7 => (⟨8, -10, 2⟩, ⟨32, -6, -2⟩)
  | 8 => (⟨-52, 14, 2⟩, ⟨-12, -2, 2⟩)

/-- `(num, den)`: the sixteen squared radii `num / den`. -/
def cls : List (Z3 × ℤ) :=
  [(⟨1296, 0, 0⟩, 1),
   (⟨15984, -13824, 3024⟩, 1),
   (⟨15984, -2160, -864⟩, 1),
   (⟨153360, -28080, 19872⟩, 169),
   (⟨-1584, 144, 576⟩, 1),
   (⟨10512, -2016, -288⟩, 1),
   (⟨166320, -166752, 60048⟩, 289),
   (⟨3024, -2160, 432⟩, 1),
   (⟨249264, -29376, -16416⟩, 1),
   (⟨3760, -3248, 832⟩, 1),
   (⟨432, -216, 108⟩, 1),
   (⟨2160, -1080, 216⟩, 1),
   (⟨-165456, 61344, 19872⟩, 1),
   (⟨432, 432, 432⟩, 1),
   (⟨432, -864, 432⟩, 1),
   (⟨2304, -1152, 144⟩, 1)]

def dx (i j : Fin 9) : Z3 := sub (pt j).1 (pt i).1
def dy (i j : Fin 9) : Z3 := sub (pt j).2 (pt i).2
def nm (i j : Fin 9) : Z3 := add (mul (dx i j) (dx i j)) (smul 3 (mul (dy i j) (dy i j)))
def D (i j k : Fin 9) : Z3 := sub (mul (dx i j) (dy i k)) (mul (dy i j) (dx i k))
/-- The incircle determinant of `j, k, l` relative to `i`. -/
def E (i j k l : Fin 9) : Z3 :=
  add (add (mul (nm i j) (D i k l)) (mul (nm i k) (D i l j))) (mul (nm i l) (D i j k))

set_option maxRecDepth 100000 in
theorem chkD : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → nz (D i j k) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chkE : ∀ i j k l : Fin 9, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) →
    nz (E i j k l) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chkR : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → ∃ c ∈ cls, 0 < c.2 ∧
    smul c.2 (mul (mul (nm i j) (nm i k)) (nm j k)) =
      smul 12 (mul (mul (D i j k) (D i j k)) c.1) := by
  decide +kernel

/-! ## Geometry -/

/-- `|pq|² |pr|² |qr|² = 4 ρ² (2 area)²`, for three points at distance `ρ` from the origin. -/
lemma circum (a0 a1 b0 b1 e0 e1 R : ℝ) (ha : a0 ^ 2 + a1 ^ 2 = R) (hb : b0 ^ 2 + b1 ^ 2 = R)
    (he : e0 ^ 2 + e1 ^ 2 = R) :
    ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) * ((a0 - e0) ^ 2 + (a1 - e1) ^ 2) *
      ((b0 - e0) ^ 2 + (b1 - e1) ^ 2) =
    4 * R * ((b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) ^ 2 := by
  linear_combination (-3*R*b0^2 + 6*R*b0*e0 + R*b1^2 - 2*R*b1*e1 - 3*R*e0^2 + R*e1^2 + a0^2*b0^2 - 2*a0^2*b0*e0 + a0^2*b1^2 - 2*a0^2*b1*e1 + a0^2*e0^2 + a0^2*e1^2 - 2*a0*b0^3 + 2*a0*b0^2*e0 - 2*a0*b0*b1^2 + 4*a0*b0*b1*e1 + 2*a0*b0*e0^2 - 2*a0*b0*e1^2 - 2*a0*b1^2*e0 + 4*a0*b1*e0*e1 - 2*a0*e0^3 - 2*a0*e0*e1^2 + a1^2*b0^2 - 2*a1^2*b0*e0 + a1^2*b1^2 - 2*a1^2*b1*e1 + a1^2*e0^2 + a1^2*e1^2 - 2*a1*b0^2*b1 - 2*a1*b0^2*e1 + 4*a1*b0*b1*e0 + 4*a1*b0*e0*e1 - 2*a1*b1^3 + 2*a1*b1^2*e1 - 2*a1*b1*e0^2 + 2*a1*b1*e1^2 - 2*a1*e0^2*e1 - 2*a1*e1^3 + b0^4 - 2*b0^3*e0 + 2*b0^2*b1^2 + 2*b0^2*b1*e1 + 2*b0^2*e0^2 + 2*b0^2*e1^2 - 2*b0*b1^2*e0 - 8*b0*b1*e0*e1 - 2*b0*e0^3 - 2*b0*e0*e1^2 + b1^4 + 2*b1^3*e1 + 2*b1^2*e0^2 - 6*b1^2*e1^2 + 2*b1*e0^2*e1 + 2*b1*e1^3 + e0^4 + 2*e0^2*e1^2 + e1^4) * ha + (2*R^2 - 4*R*a0^2 - 2*R*a0*b0 + 4*R*a0*e0 - 2*R*a1*b1 + R*b0^2 - 2*R*b0*e0 + R*b1^2 + 2*R*b1*e1 - R*e0^2 - 5*R*e1^2 + 4*a0^2*b0*e0 - 4*a0^2*b1*e1 + 8*a0^2*e1^2 + 4*a0*a1*b0*e1 + 4*a0*a1*b1*e0 - 8*a0*a1*e0*e1 - 2*a0*b0^2*e0 + 2*a0*b0*e0^2 - 2*a0*b0*e1^2 - 2*a0*b1^2*e0 + 4*a0*b1*e0*e1 - 2*a0*e0^3 - 2*a0*e0*e1^2 - 2*a1*b0^2*e1 + 4*a1*b0*e0*e1 - 2*a1*b1^2*e1 - 2*a1*b1*e0^2 + 2*a1*b1*e1^2 + 2*a1*e0^2*e1 + 2*a1*e1^3 + b0^2*e0^2 + b0^2*e1^2 - 2*b0*e0^3 - 2*b0*e0*e1^2 + b1^2*e0^2 + b1^2*e1^2 - 2*b1*e0^2*e1 - 2*b1*e1^3 + e0^4 + 2*e0^2*e1^2 + e1^4) * hb + (-2*R^2 + 4*R*a0^2 + 2*R*a0*b0 - 4*R*a0*e0 + 2*R*a1*b1 + 4*R*b0^2 - 4*R*b0*e0 + 2*R*e0^2 + 2*R*e1^2 - 8*a0^2*b0^2 + 4*a0^2*b0*e0 - 4*a0^2*b1*e1 - 8*a0*a1*b0*b1 + 4*a0*a1*b0*e1 + 4*a0*a1*b1*e0 + 4*a0*b0^2*e0 + 4*a0*b0*b1*e1 - 2*a0*b0*e0^2 - 2*a0*b0*e1^2 - 4*a1*b0^2*e1 + 4*a1*b0*b1*e0 - 2*a1*b1*e0^2 - 2*a1*b1*e1^2) * he

lemma exists_root : ∃ v : ℝ, v ^ 3 = 18 * v - 26 := by
  have hc : ContinuousOn (fun x : ℝ ↦ x ^ 3 - 18 * x + 26) (Set.Icc (-5) 0) := by fun_prop
  have := intermediate_value_Icc (by norm_num : (-5 : ℝ) ≤ 0) hc
  obtain ⟨v, -, hv⟩ := this (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨v, by simp only at hv; linarith⟩

noncomputable def q (v : ℝ) (i : Fin 9) : ℝ² :=
  !₂[ev v (pt i).1, √3 * ev v (pt i).2]

section
variable {v : ℝ} (hv : v ^ 3 = 18 * v - 26)
include hv

lemma ev_nm (i j : Fin 9) : ev v (nm i j) =
    (q v i 0 - q v j 0) ^ 2 + (q v i 1 - q v j 1) ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [nm, dx, dy, ev_add, ev_mul hv, ev_smul, ev_sub, q]
  simp
  linear_combination (-(ev v (pt i).2 - ev v (pt j).2) ^ 2) * h3

lemma ev_D (i j k : Fin 9) : √3 * ev v (D i j k) =
    (q v j 0 - q v i 0) * (q v k 1 - q v i 1) - (q v j 1 - q v i 1) * (q v k 0 - q v i 0) := by
  simp only [D, dx, dy, ev_mul hv, ev_sub, q]
  simp
  ring

lemma D_ne {i j k : Fin 9} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) :
    (q v j 0 - q v i 0) * (q v k 1 - q v i 1) - (q v j 1 - q v i 1) * (q v k 0 - q v i 0) ≠ 0 := by
  rw [← ev_D hv]
  exact mul_ne_zero (by positivity) (ev_ne hv (chkD i j k h1 h2 h3))

lemma q_inj : Function.Injective (q v) := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 9, j ≠ k ∧ i ≠ k := by
    clear hij hne; revert i j; decide
  apply D_ne hv hne hk1 hk2
  rw [hij]; ring

lemma not_collinear {i j k : Fin 9} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) :
    ¬ Collinear ℝ {q v i, q v j, q v k} := by
  intro hc
  apply D_ne hv h1 h2 h3
  rw [collinear_iff_of_mem (p₀ := q v i) (by simp)] at hc
  obtain ⟨w, hw⟩ := hc
  obtain ⟨r, hr⟩ := hw (q v j) (by simp)
  obtain ⟨s, hs⟩ := hw (q v k) (by simp)
  rw [hr, hs]
  simp
  ring

lemma radius_mem {i j k : Fin 9} (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) {c : ℝ²} {ρ : ℝ}
    (hi : dist (q v i) c = ρ) (hj : dist (q v j) c = ρ) (hk : dist (q v k) c = ρ) :
    ∃ t ∈ cls, ρ = √(ev v t.1 / t.2) := by
  have hρ : 0 ≤ ρ := hi ▸ dist_nonneg
  have key : ∀ l, dist (q v l) c = ρ → (q v l 0 - c 0) ^ 2 + (q v l 1 - c 1) ^ 2 = ρ ^ 2 := by
    intro l hl
    rw [← hl, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
  have hC := circum _ _ _ _ _ _ _ (key i hi) (key j hj) (key k hk)
  obtain ⟨t, ht, htp, hte⟩ := chkR i j k h1 h2 h3
  refine ⟨t, ht, ?_⟩
  have e := congrArg (ev v) hte
  simp only [ev_smul, ev_mul hv, ev_nm hv] at e
  have h3' : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hD := ev_ne hv (chkD i j k h1 h2 h3)
  have hDe := ev_D hv i j k
  have htp' : (0 : ℝ) < t.2 := by exact_mod_cast htp
  have hfin : (12 * ev v (D i j k) ^ 2) * (t.2 * ρ ^ 2) =
      (12 * ev v (D i j k) ^ 2) * ev v t.1 := by
    have e1 : (q v j 0 - c 0 - (q v i 0 - c 0)) * (q v k 1 - c 1 - (q v i 1 - c 1)) -
        (q v j 1 - c 1 - (q v i 1 - c 1)) * (q v k 0 - c 0 - (q v i 0 - c 0)) =
        √3 * ev v (D i j k) := by rw [hDe]; ring
    rw [e1] at hC
    push_cast at e
    linear_combination e - (t.2 : ℝ) * hC - (4 * t.2 * ρ ^ 2 * ev v (D i j k) ^ 2) * h3'
  have h4 : (t.2 : ℝ) * ρ ^ 2 = ev v t.1 := mul_left_cancel₀ (by positivity) hfin
  have h5 : ev v t.1 / t.2 = ρ ^ 2 := by rw [← h4]; field_simp
  rw [h5, Real.sqrt_sq hρ]

lemma not_concyclic {i j k l : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) {c : ℝ²} {ρ : ℝ} (hi : dist (q v i) c = ρ)
    (hj : dist (q v j) c = ρ) (hk : dist (q v k) c = ρ) (hl : dist (q v l) c = ρ) : False := by
  have key : ∀ l, dist (q v l) c = ρ → (q v l 0 - c 0) ^ 2 + (q v l 1 - c 1) ^ 2 = ρ ^ 2 := by
    intro l hl
    rw [← hl, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
  have ki := key i hi
  have kj := key j hj
  have kk := key k hk
  have kl := key l hl
  apply mul_ne_zero (by positivity : √3 ≠ 0) (ev_ne hv (chkE i j k l ⟨hij, hik, hil, hjk, hjl, hkl⟩))
  simp only [E, ev_add, ev_mul hv, mul_add]
  have a1 := ev_D hv i k l
  have a2 := ev_D hv i l j
  have a3 := ev_D hv i j k
  have n1 : ev v (nm i j) = 2 * ((q v j 0 - q v i 0) * (c 0 - q v i 0) +
      (q v j 1 - q v i 1) * (c 1 - q v i 1)) := by
    rw [ev_nm hv]; linear_combination kj - ki
  have n2 : ev v (nm i k) = 2 * ((q v k 0 - q v i 0) * (c 0 - q v i 0) +
      (q v k 1 - q v i 1) * (c 1 - q v i 1)) := by
    rw [ev_nm hv]; linear_combination kk - ki
  have n3 : ev v (nm i l) = 2 * ((q v l 0 - q v i 0) * (c 0 - q v i 0) +
      (q v l 1 - q v i 1) * (c 1 - q v i 1)) := by
    rw [ev_nm hv]; linear_combination kl - ki
  rw [n1, n2, n3]
  linear_combination
    (2 * ((q v j 0 - q v i 0) * (c 0 - q v i 0) + (q v j 1 - q v i 1) * (c 1 - q v i 1))) * a1 +
    (2 * ((q v k 0 - q v i 0) * (c 0 - q v i 0) + (q v k 1 - q v i 1) * (c 1 - q v i 1))) * a2 +
    (2 * ((q v l 0 - q v i 0) * (c 0 - q v i 0) + (q v l 1 - q v i 1) * (c 1 - q v i 1))) * a3
end

/-- **Main theorem.** There are nine points in the plane, no three collinear and no four
concyclic, whose triples determine at most sixteen different circumradii. -/
theorem exists_nine : ∃ P : Finset ℝ², P.card = 9 ∧ InGeneralPosition (P : Set ℝ²) ∧
    numRadii (P : Set ℝ²) ≤ 16 := by
  classical
  obtain ⟨v, hv⟩ := exists_root
  have inj := q_inj hv
  refine ⟨Finset.univ.image (q v), ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]; simp
  · intro x hx y hy z hz hxy hyz hxz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy hz
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    exact not_collinear (i := i) (j := j) (k := k) hv (fun e ↦ hxy (e ▸ rfl)) (fun e ↦ hyz (e ▸ rfl)) (fun e ↦ hxz (e ▸ rfl))
  · rintro T hT hT4 ⟨c, ρ, hc⟩
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Set.ncard_eq_four.mp hT4
    have hx := hT (show x ∈ _ by simp)
    have hy := hT (show y ∈ _ by simp)
    have hz := hT (show z ∈ _ by simp)
    have hw := hT (show w ∈ _ by simp)
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy hz hw
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨l, rfl⟩ := hw
    exact not_concyclic (i := i) (j := j) (k := k) (l := l) hv (fun e ↦ hxy (e ▸ rfl)) (fun e ↦ hxz (e ▸ rfl)) (fun e ↦ hxw (e ▸ rfl))
      (fun e ↦ hyz (e ▸ rfl)) (fun e ↦ hyw (e ▸ rfl)) (fun e ↦ hzw (e ▸ rfl))
      (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp))
  · let F : Finset ℝ := (cls.map fun t ↦ √(ev v t.1 / t.2)).toFinset
    have hF : F.card ≤ 16 := (List.toFinset_card_le _).trans (by simp [cls])
    have hsub : circleRadii ((Finset.univ.image (q v) : Finset ℝ²) : Set ℝ²) ⊆ (F : Set ℝ) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨U, hU, hU3⟩ := Set.exists_subset_card_eq hs
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.ncard_eq_three.mp hU3
      have hx := hU (show x ∈ _ by simp)
      have hy := hU (show y ∈ _ by simp)
      have hz := hU (show z ∈ _ by simp)
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_ofPred_eq,
        Set.mem_range] at hx hy hz
      obtain ⟨⟨i, rfl⟩, hi⟩ := hx
      obtain ⟨⟨j, rfl⟩, hj⟩ := hy
      obtain ⟨⟨k, rfl⟩, hk⟩ := hz
      obtain ⟨t, ht, hρ⟩ := radius_mem (i := i) (j := j) (k := k) hv (fun e ↦ hxy (e ▸ rfl)) (fun e ↦ hyz (e ▸ rfl))
        (fun e ↦ hxz (e ▸ rfl)) (mem_sphere.mp hi) (mem_sphere.mp hj) (mem_sphere.mp hk)
      simp only [F, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
      exact ⟨t, ht, hρ.symm⟩
    calc numRadii _ ≤ (F : Set ℝ).ncard := Set.ncard_le_ncard hsub F.finite_toSet
      _ = F.card := Set.ncard_coe_finset F
      _ ≤ 16 := hF

/-- `h 9 ≤ 16` for the function `h` of Erdős Problem 831. -/
theorem h_nine_le : h 9 ≤ 16 := by
  obtain ⟨P, hc, hP, hn⟩ := exists_nine
  have h1 : h 9 ≤ numRadii (P : Set ℝ²) := by
    unfold h
    exact Nat.sInf_le ⟨P, hc, hP, rfl⟩
  exact h1.trans hn

end Erdos831

#print axioms Erdos831.h_nine_le
