import Langlands.Algebra.RosatiSymmetricQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basis

/-! # The symmetric cotangent dimension for an exchanged pair of matrix factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.RosatiSymmetric

open Matrix

/-- Two matrices with the exchange-transpose operation. -/
structure ExchangedMatrices (K r : Type*) where
  left : Matrix r r K
  right : Matrix r r K

instance {K r : Type*} : Star (ExchangedMatrices K r) :=
  ⟨fun a => ⟨a.rightᵀ, a.leftᵀ⟩⟩

@[simp]
theorem ExchangedMatrices.star_left {K r : Type*} (a : ExchangedMatrices K r) :
    (star a).left = a.rightᵀ := rfl

@[simp]
theorem ExchangedMatrices.star_right {K r : Type*} (a : ExchangedMatrices K r) :
    (star a).right = a.leftᵀ := rfl

variable {K r p q : Type*} [Field K] [Fintype r]

/-- Copies of the column module, with the same matrix acting in every copy. -/
def columnAction (p : Type*) (a : Matrix r r K) : Module.End K (p → r → K) :=
  LinearMap.pi fun i => a.mulVecLin.comp (LinearMap.proj i)

@[simp]
theorem columnAction_apply (a : Matrix r r K) (x : p → r → K) (i : p) :
    columnAction p a x i = a *ᵥ x i := rfl

/-- The two matrix factors act independently on the two families of columns. -/
def exchangedAction (p q : Type*) (a : ExchangedMatrices K r) :
    Module.End K ((p → r → K) × (q → r → K)) :=
  (columnAction p a.left).prodMap (columnAction q a.right)

private abbrev L := p → r → K
private abbrev R := q → r → K

private def inLeft : L (K := K) (r := r) (p := p) →ₗ[K]
    L (K := K) (r := r) (p := p) × R (K := K) (r := r) (q := q) :=
  LinearMap.inl _ _ _

private def inRight : R (K := K) (r := r) (q := q) →ₗ[K]
    L (K := K) (r := r) (p := p) × R (K := K) (r := r) (q := q) :=
  LinearMap.inr _ _ _

private theorem columnAction_single [DecidableEq p] (a : Matrix r r K) (i : p) (u : r → K) :
    columnAction p a (Pi.single i u) = Pi.single i (a *ᵥ u) := by
  ext j k
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h, Matrix.mulVec_zero]

private theorem rowForm_eq [DecidableEq r] (r₀ : r)
    (b : (r → K) →ₗ[K] (r → K) →ₗ[K] K)
    (h : ∀ (a : Matrix r r K) u v, b (a *ᵥ u) v = b u (aᵀ *ᵥ v)) :
    b = b (Pi.single r₀ 1) (Pi.single r₀ 1) • dotProductBilin K K := by
  apply LinearMap.pi_ext
  intro i t
  apply LinearMap.ext
  intro v
  have hunit := h (Matrix.single i r₀ (1 : K)) (Pi.single r₀ 1) v
  rw [Matrix.transpose_single, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq] at hunit
  simp only [Pi.single_eq_same, mul_one, one_smul, one_mul, map_smul] at hunit
  have hs : Pi.single i t = t • Pi.single i (1 : K) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hs, map_smul, LinearMap.smul_apply, hunit]
  simp [dotProductBilin, single_dotProduct, mul_comm]

variable [Fintype p] [Fintype q]

private def crossForm (c : p → q → K) : (p → r → K) →ₗ[K] (q → r → K) →ₗ[K] K :=
  ∑ i : p, ∑ j : q, c i j •
    (((dotProductBilin K K).comp (LinearMap.proj i)).compl₂ (LinearMap.proj j))

private theorem crossForm_apply (c : p → q → K) (x : p → r → K) (y : q → r → K) :
    crossForm (r := r) c x y = ∑ i, ∑ j, c i j * (x i ⬝ᵥ y j) := by
  simp [crossForm, LinearMap.sum_apply, dotProductBilin]

private theorem crossForm_single [DecidableEq p] [DecidableEq q]
    (c : p → q → K) (i : p) (j : q) (u v : r → K) :
    crossForm c (Pi.single i u) (Pi.single j v) = c i j * (u ⬝ᵥ v) := by
  rw [crossForm_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · simp
  · intro i' _ hi'
    simp [Pi.single_eq_of_ne hi']
  · simp

private theorem crossForm_adjoint (c : p → q → K) (a : Matrix r r K)
    (x : p → r → K) (y : q → r → K) :
    crossForm c (columnAction p a x) y = crossForm c x (columnAction q aᵀ y) := by
  simp_rw [crossForm_apply, columnAction_apply, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct_comm]

private theorem crossForm_unique [DecidableEq r] [DecidableEq p] [DecidableEq q] (r₀ : r)
    (b : (p → r → K) →ₗ[K] (q → r → K) →ₗ[K] K)
    (h : ∀ (a : Matrix r r K) x y,
      b (columnAction p a x) y = b x (columnAction q aᵀ y)) :
    b = crossForm (fun i j => b (Pi.single i (Pi.single r₀ 1)) (Pi.single j (Pi.single r₀ 1))) := by
  apply LinearMap.pi_ext
  intro i u
  apply LinearMap.pi_ext
  intro j v
  let b₀ := (b.comp (LinearMap.single K (fun _ : p => r → K) i)).compl₂
    (LinearMap.single K (fun _ : q => r → K) j)
  have heq := rowForm_eq r₀ b₀ (by
    intro a u v
    simpa [b₀, columnAction_single] using h a (Pi.single i u) (Pi.single j v))
  rw [crossForm_single]
  exact congrArg (fun (b' : (r → K) →ₗ[K] (r → K) →ₗ[K] K) => b' u v) heq

local notation "V" => (p → r → K) × (q → r → K)
local notation "F" => forms (exchangedAction p q (r := r) (K := K)) (I := K)

private def crossPart (b : V →ₗ[K] V →ₗ[K] K) : (p → r → K) →ₗ[K] (q → r → K) →ₗ[K] K :=
  (b.comp inLeft).compl₂ inRight

private def symmetricForm (c : p → q → K) : V →ₗ[K] V →ₗ[K] K :=
  let b := (crossForm c).comp (LinearMap.fst K (p → r → K) (q → r → K))
  let d := b.compl₂ (LinearMap.snd K (p → r → K) (q → r → K))
  d + d.flip

private theorem symmetricForm_apply (c : p → q → K) (x y : V) :
    symmetricForm c x y = crossForm c x.1 y.2 + crossForm c y.1 x.2 := rfl

private def fromCoefficients (c : p → q → K) : F :=
  ⟨symmetricForm c, ⟨fun x y => by simp [symmetricForm_apply, add_comm], by
    intro a x y
    change crossForm c (columnAction p a.left x.1) y.2 +
      crossForm c y.1 (columnAction q a.right x.2) =
      crossForm c x.1 (columnAction q a.leftᵀ y.2) +
      crossForm c (columnAction p a.rightᵀ y.1) x.2
    rw [crossForm_adjoint, crossForm_adjoint c a.rightᵀ, Matrix.transpose_transpose]⟩⟩

variable [DecidableEq r]

omit [Fintype p] [Fintype q] in
private theorem sameLeft_zero (b : F) (x y : p → r → K) :
    b.1 (inLeft x) (inLeft y) = 0 := by
  simpa [exchangedAction, inLeft, columnAction, Matrix.mulVecLin_one, LinearMap.pi_zero,
    show ((0 : p → r → K), (0 : q → r → K)) = (0 : V) from rfl] using
    b.2.2 (⟨1, 0⟩ : ExchangedMatrices K r) (inLeft x) (inLeft y)

omit [Fintype p] [Fintype q] in
private theorem sameRight_zero (b : F) (x y : q → r → K) :
    b.1 (inRight x) (inRight y) = 0 := by
  simpa [exchangedAction, inRight, columnAction, Matrix.mulVecLin_one, LinearMap.pi_zero,
    show ((0 : p → r → K), (0 : q → r → K)) = (0 : V) from rfl] using
    b.2.2 (⟨0, 1⟩ : ExchangedMatrices K r) (inRight x) (inRight y)

omit [Fintype p] [Fintype q] in
private theorem form_determined (b : F) (x y : V) :
    b.1 x y = crossPart b.1 x.1 y.2 + crossPart b.1 y.1 x.2 := by
  have hx : inLeft x.1 + inRight x.2 = x := by ext <;> simp [inLeft, inRight]
  have hy : inLeft y.1 + inRight y.2 = y := by ext <;> simp [inLeft, inRight]
  conv_lhs => rw [← hx, ← hy]
  simp only [map_add, LinearMap.add_apply, sameLeft_zero, sameRight_zero, zero_add, add_zero]
  rw [b.2.1 (inRight x.2) (inLeft y.1), add_comm]
  rfl

omit [Fintype p] [Fintype q] [DecidableEq r] in
private theorem crossPart_adjoint (b : F) (a : Matrix r r K) (x : p → r → K) (y : q → r → K) :
    crossPart b.1 (columnAction p a x) y = crossPart b.1 x (columnAction q aᵀ y) := by
  simpa [crossPart, exchangedAction, inLeft, inRight] using
    b.2.2 (⟨a, 0⟩ : ExchangedMatrices K r) (inLeft x) (inRight y)

variable [DecidableEq p] [DecidableEq q]

/-- Evaluation on one row identifies the scalar-valued forms with the multiplicity block. -/
def exchangedFormsEquiv (r₀ : r) : F ≃ₗ[K] (p → q → K) where
  toFun b i j := crossPart b.1 (Pi.single i (Pi.single r₀ 1)) (Pi.single j (Pi.single r₀ 1))
  invFun := fromCoefficients
  left_inv b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [form_determined b, crossForm_unique r₀ (crossPart b.1) (crossPart_adjoint b)]
    rfl
  right_inv c := by
    funext i j
    change symmetricForm c (inLeft _) (inRight _) = _
    rw [symmetricForm_apply]
    simp [inLeft, inRight, crossForm_single]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Each exchanged pair contributes the product of the two column multiplicities. -/
theorem finrank_cotangent_exchangedMatrices (r₀ : r) :
    Module.finrank K (Cotangent (exchangedAction p q (r := r) (K := K))) =
      Fintype.card p * Fintype.card q := by
  have h := ((homEquivForms (I := K) (exchangedAction p q (r := r) (K := K))).trans
    (exchangedFormsEquiv (K := K) (p := p) (q := q) r₀)).finrank_eq
  rw [show Module.finrank K (Cotangent (exchangedAction p q (r := r) (K := K)) →ₗ[K] K) =
    Module.finrank K (Cotangent (exchangedAction p q (r := r) (K := K))) from Subspace.dual_finrank_eq] at h
  rw [h, Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

end Langlands.Algebra.RosatiSymmetric
