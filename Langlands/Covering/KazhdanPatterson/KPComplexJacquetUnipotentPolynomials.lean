import Langlands.Covering.KazhdanPatterson.KPComplexJacquetWeightedPolynomials
import Langlands.Group.GL.InversionUnipotentHaar

/-!
# Polynomial matrices on the coordinates of the upper unipotent group

The coordinates of the upper unipotent group of `GL_r(ℂ)` used by the Kazhdan–Patterson Jacquet
integral, the matrix of coordinate functions and its inverse, and matrices of polynomial
functions whose entries have weights bounded along the diagonals. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeightedPolynomial

open Langlands.GeneralLinear

variable {r : ℕ}

/-- The coordinates of the upper unipotent group: the inversion roots of the reversal. -/
abbrev Coord (r : ℕ) := InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))

theorem isInversionRoot_revPerm_iff (i j : Fin r) :
    IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) (i, j) ↔ i < j := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hinv : (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ = Fin.revPerm := by
      ext x; simp [Equiv.Perm.inv_def]
    rw [hinv]
    simpa [Fin.rev_lt_rev] using h

/-- The coordinate at the position `(i, j)`, `i < j`. -/
def coordAt (i j : Fin r) (h : i < j) : Coord r := ⟨(i, j), (isInversionRoot_revPerm_iff i j).2 h⟩

/-- The weight `j - i` of the coordinate at `(i, j)`. -/
def coordHt (p : Coord r) : ℕ := p.1.2.val - p.1.1.val

theorem coordHt_coordAt (i j : Fin r) (h : i < j) :
    (coordHt (coordAt i j h) : ℤ) = (j : ℤ) - i := by
  simp only [coordHt, coordAt]
  have : (i : ℕ) < j := h
  omega

/-- Polynomial functions on the coordinates. -/
abbrev PolyFun (r : ℕ) := (Coord r → ℂ) → ℂ

/-- The weight spaces for the coordinate weights. -/
abbrev wS (r : ℕ) (W : ℤ) : Submodule ℂ (PolyFun r) := weightSpace (coordHt (r := r)) W

/-! ### Weighted matrices -/

/-- A matrix of polynomial functions whose entry at `(a, b)` has weight at most `b - a + δ`. -/
def IsWMat (δ : ℤ) (A : Matrix (Fin r) (Fin r) (PolyFun r)) : Prop :=
  ∀ a b : Fin r, A a b ∈ wS r ((b : ℤ) - a + δ)

namespace IsWMat

theorem mono {δ δ' : ℤ} (h : δ ≤ δ') {A : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A) :
    IsWMat δ' A := fun a b => weightSpace_mono _ (by linarith) (hA a b)

theorem add {δ : ℤ} {A B : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A)
    (hB : IsWMat δ B) : IsWMat δ (A + B) := fun a b => Submodule.add_mem _ (hA a b) (hB a b)

theorem sub {δ : ℤ} {A B : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A)
    (hB : IsWMat δ B) : IsWMat δ (A - B) := fun a b => Submodule.sub_mem _ (hA a b) (hB a b)

theorem smul {δ : ℤ} (c : ℂ) {A : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A) :
    IsWMat δ (c • A) := fun a b => Submodule.smul_mem _ c (hA a b)

theorem mul {δ δ' : ℤ} {A B : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A)
    (hB : IsWMat δ' B) : IsWMat (δ + δ') (A * B) := by
  intro a b
  rw [Matrix.mul_apply]
  apply Submodule.sum_mem
  intro c _
  have h := mul_mem_weightSpace _ (hA a c) (hB c b)
  convert h using 2
  ring

theorem sum {δ : ℤ} {ι : Type*} (s : Finset ι) {A : ι → Matrix (Fin r) (Fin r) (PolyFun r)}
    (hA : ∀ i ∈ s, IsWMat δ (A i)) : IsWMat δ (∑ i ∈ s, A i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun i hi => hA i hi a b

theorem pow {A : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat 0 A)
    (h1 : IsWMat 0 (1 : Matrix (Fin r) (Fin r) (PolyFun r))) :
    ∀ n : ℕ, IsWMat 0 (A ^ n)
  | 0 => by simpa using h1
  | n + 1 => by
    rw [pow_succ]
    simpa using (pow hA h1 n).mul hA

theorem apply_eq_zero {δ : ℤ} {A : Matrix (Fin r) (Fin r) (PolyFun r)} (hA : IsWMat δ A)
    {a b : Fin r} (h : (b : ℤ) - a + δ < 0) : A a b = 0 :=
  eq_zero_of_mem_weightSpace _ h (hA a b)

end IsWMat

/-- The matrix of constant functions attached to a complex matrix. -/
def constMat (X : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  X.map fun c _ => c

theorem constMat_mul (X Y : Matrix (Fin r) (Fin r) ℂ) :
    constMat (X * Y) = constMat X * constMat Y := by
  have h : constMat (r := r) = (Pi.constRingHom (Coord r → ℂ) ℂ).mapMatrix := by
    funext Z; rfl
  rw [h, map_mul]

theorem constMat_add (X Y : Matrix (Fin r) (Fin r) ℂ) :
    constMat (X + Y) = constMat X + constMat Y := by
  ext a b x; simp [constMat]

theorem isWMat_constMat {δ : ℤ} (X : Matrix (Fin r) (Fin r) ℂ)
    (hX : ∀ a b : Fin r, (b : ℤ) - a + δ < 0 → X a b = 0) : IsWMat δ (constMat X) := by
  intro a b
  by_cases h : (b : ℤ) - a + δ < 0
  · have : constMat X a b = 0 := by
      funext x; simp [constMat, hX a b h]
    rw [this]
    exact Submodule.zero_mem _
  · exact const_mem_weightSpace _ _ (not_lt.mp h)

theorem isWMat_one : IsWMat (r := r) 0 1 := by
  intro a b
  by_cases h : a = b
  · subst h
    simpa using one_mem_weightSpace (coordHt (r := r)) (le_refl (0 : ℤ))
  · rw [Matrix.one_apply_ne h]
    exact Submodule.zero_mem _

/-! ### The coordinate matrix and its inverse -/

/-- The upper unipotent matrix of coordinate functions, conjugated entrywise when `ε = true`. -/
def nHat (ε : Bool) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  fun i j => if h : i < j then coordFun (coordAt i j h, ε) else if i = j then 1 else 0

theorem nHat_apply_of_lt (ε : Bool) {i j : Fin r} (h : i < j) :
    nHat ε i j = coordFun (coordAt i j h, ε) := by
  simp [nHat, h]

theorem nHat_apply_self (ε : Bool) (i : Fin r) : nHat ε i i = 1 := by
  simp [nHat]

theorem nHat_apply_of_gt (ε : Bool) {i j : Fin r} (h : j < i) : nHat ε i j = 0 := by
  simp [nHat, not_lt.mpr h.le, h.ne']

theorem isWMat_nHat (ε : Bool) : IsWMat (r := r) 0 (nHat ε) := by
  intro a b
  rcases lt_trichotomy a b with h | rfl | h
  · rw [nHat_apply_of_lt ε h]
    apply coordFun_mem
    rw [coordHt_coordAt]
    linarith
  · rw [nHat_apply_self]
    simpa using one_mem_weightSpace (coordHt (r := r)) (le_refl (0 : ℤ))
  · rw [nHat_apply_of_gt ε h]
    exact Submodule.zero_mem _

/-- The strictly upper triangular part `1 - n̂`. -/
def nStrict (ε : Bool) : Matrix (Fin r) (Fin r) (PolyFun r) := 1 - nHat ε

theorem nStrict_apply_eq_zero (ε : Bool) {i j : Fin r} (h : j ≤ i) : nStrict ε i j = 0 := by
  rcases h.lt_or_eq with h | rfl
  · simp [nStrict, Matrix.one_apply_ne h.ne', nHat_apply_of_gt ε h]
  · simp [nStrict, nHat_apply_self]

theorem nStrict_pow_apply_eq_zero (ε : Bool) :
    ∀ (m : ℕ) (i j : Fin r), (j : ℕ) < i + m → (nStrict ε ^ m) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, Matrix.one_apply_ne]
    intro hij
    subst hij
    omega
  | m + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : (c : ℕ) < i + m
    · rw [nStrict_pow_apply_eq_zero ε m i c hc, zero_mul]
    · rw [nStrict_apply_eq_zero ε (j := j) (i := c) (by
        rw [Fin.le_def]; omega), mul_zero]

theorem nStrict_pow_card (ε : Bool) : nStrict (r := r) ε ^ r = 0 := by
  ext i j
  rw [nStrict_pow_apply_eq_zero ε r i j (by omega)]
  rfl

/-- The inverse of `n̂`, as the finite geometric series in `1 - n̂`. -/
def nInv (ε : Bool) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  ∑ m ∈ Finset.range r, nStrict ε ^ m

theorem nHat_mul_nInv (ε : Bool) : nHat (r := r) ε * nInv ε = 1 := by
  have h : nHat (r := r) ε = 1 - nStrict ε := by simp [nStrict]
  rw [h, nInv, mul_neg_geom_sum, nStrict_pow_card, sub_zero]

theorem nInv_mul_nHat (ε : Bool) : nInv (r := r) ε * nHat ε = 1 := by
  have h : nHat (r := r) ε = 1 - nStrict ε := by simp [nStrict]
  rw [h, nInv, geom_sum_mul_neg, nStrict_pow_card, sub_zero]

theorem isWMat_nStrict (ε : Bool) : IsWMat (r := r) 0 (nStrict ε) :=
  isWMat_one.sub (isWMat_nHat ε)

theorem isWMat_nInv (ε : Bool) : IsWMat (r := r) 0 (nInv ε) :=
  IsWMat.sum _ fun m _ => IsWMat.pow (isWMat_nStrict ε) isWMat_one m

/-! ### Evaluation -/

/-- Evaluation of a matrix of functions at a point. -/
def evalMat (x : Coord r → ℂ) : Matrix (Fin r) (Fin r) (PolyFun r) →+* Matrix (Fin r) (Fin r) ℂ :=
  (Pi.evalRingHom (fun _ : Coord r → ℂ => ℂ) x).mapMatrix

theorem evalMat_apply (x : Coord r → ℂ) (A : Matrix (Fin r) (Fin r) (PolyFun r)) (i j : Fin r) :
    evalMat x A i j = A i j x := rfl

theorem evalMat_constMat (x : Coord r → ℂ) (X : Matrix (Fin r) (Fin r) ℂ) :
    evalMat x (constMat X) = X := by
  ext i j; rfl

/-- The upper unipotent matrix with coordinates `x`. -/
def unipMat (x : Coord r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  ((((inversionCoordinates (F := ℂ) (Fin.revPerm : Equiv.Perm (Fin r))).symm x).val :
    Langlands.GeneralLinear r ℂ) : Matrix (Fin r) (Fin r) ℂ)

theorem unipMat_apply (x : Coord r → ℂ) (i j : Fin r) :
    unipMat x i j = if h : i < j then x (coordAt i j h) else if i = j then 1 else 0 := by
  unfold unipMat
  rw [inversionCoordinates_symm_entry]
  by_cases h : i < j
  · rw [dite_eq_left ((isInversionRoot_revPerm_iff i j).2 h), dite_eq_left h]
    rfl
  · rw [dite_eq_right (fun h' => h ((isInversionRoot_revPerm_iff i j).1 h')), dite_eq_right h]

theorem evalMat_nHat_false (x : Coord r → ℂ) : evalMat x (nHat false) = unipMat x := by
  ext i j
  rw [evalMat_apply, unipMat_apply, nHat]
  by_cases h : i < j
  · simp [h, coordFun]
  · by_cases h' : i = j <;> simp [h, h']

theorem evalMat_nHat_true (x : Coord r → ℂ) :
    evalMat x (nHat true) = (unipMat x).map conj := by
  ext i j
  rw [evalMat_apply, Matrix.map_apply, unipMat_apply, nHat]
  by_cases h : i < j
  · simp [h, coordFun]
  · by_cases h' : i = j <;> simp [h, h']

end Langlands.KazhdanPatterson.WeightedPolynomial
