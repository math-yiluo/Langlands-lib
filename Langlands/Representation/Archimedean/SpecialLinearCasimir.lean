import Langlands.Representation.Archimedean.WignerLemma
import Mathlib.Algebra.Lie.Classical
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The Casimir operator of `𝔰𝔩_n`

For a finite type `m` with `n` elements and a field `𝕜` of characteristic zero, let
`P(X) = X - (tr X / n) • 1` be the projection of `𝔤𝔩_n(𝕜)` onto `𝔰𝔩_n(𝕜)` and `E_{ij}` the
matrix units. The tensor `∑_{i,j} P(E_{ij}) ⊗ P(E_{ji}) ∈ 𝔰𝔩_n ⊗ 𝔰𝔩_n` is the Casimir tensor
of `𝔰𝔩_n` for the trace form `B(X, Y) = tr(XY)`. This file proves that it is symmetric,
`𝔰𝔩_n`-invariant and invariant under conjugation `X ↦ g X g⁻¹`, and defines the Casimir
operator `slCasimir π = ∑_{i,j} π(P(E_{ij})) π(P(E_{ji}))` of a representation `π` of `𝔰𝔩_n`,
as the `casimirOperator` of `Langlands.Representation.Archimedean.WignerLemma` for this
family, so that Wigner's lemma of that module applies to it. See `SpecialLinearCasimir.md`.
-/

noncomputable section

open scoped TensorProduct Kronecker

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear (sl)

universe u𝕜 um uV

variable {𝕜 : Type u𝕜} {m : Type um} [Fintype m] [DecidableEq m]

section MatrixTensor

variable [CommRing 𝕜]

/-- The entries of `x E_{ij} y`. -/
theorem mul_single_mul_apply (x y : Matrix m m 𝕜) (i j a b : m) :
    (x * Matrix.single i j (1 : 𝕜) * y) a b = x a i * y j b := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- `∑_{i,j} x E_{ij} y ⊗ E_{ji} = ∑_{i,j} E_{ij} ⊗ y E_{ji} x` in `𝔤𝔩_n ⊗ 𝔤𝔩_n`: both sides
have Kronecker entries `x_{ad} y_{cb}` at `((a, c), (b, d))`. -/
theorem sum_mul_single_mul_tmul (x y : Matrix m m 𝕜) :
    ∑ ij : m × m, (x * Matrix.single ij.1 ij.2 (1 : 𝕜) * y) ⊗ₜ[𝕜] Matrix.single ij.2 ij.1 (1 : 𝕜) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜]
        (y * Matrix.single ij.2 ij.1 (1 : 𝕜) * x) := by
  apply (kroneckerLinearEquiv m m m m 𝕜).injective
  simp only [map_sum, kroneckerLinearEquiv_tmul]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [Matrix.sum_apply, mul_single_mul_apply, Matrix.single_apply, Fintype.sum_prod_type,
    ite_and]
  ring

/-- The tensor `∑_{i,j} E_{ij} ⊗ E_{ji}` is `𝔤𝔩_n`-invariant. -/
theorem sum_lie_single_tmul_add (x : Matrix m m 𝕜) :
    ∑ ij : m × m, (⁅x, Matrix.single ij.1 ij.2 (1 : 𝕜)⁆ ⊗ₜ[𝕜] Matrix.single ij.2 ij.1 (1 : 𝕜) +
      Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜] ⁅x, Matrix.single ij.2 ij.1 (1 : 𝕜)⁆) = 0 := by
  have h1 := sum_mul_single_mul_tmul x 1
  have h2 := sum_mul_single_mul_tmul 1 x
  simp only [mul_one, one_mul] at h1 h2
  simp only [Ring.lie_def, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  abel

/-- The tensor `∑_{i,j} E_{ij} ⊗ E_{ji}` is invariant under conjugation by `g` with left
inverse `g'`. -/
theorem sum_conj_single_tmul (g g' : Matrix m m 𝕜) (h : g' * g = 1) :
    ∑ ij : m × m, (g * Matrix.single ij.1 ij.2 (1 : 𝕜) * g') ⊗ₜ[𝕜]
        (g * Matrix.single ij.2 ij.1 (1 : 𝕜) * g') =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜] Matrix.single ij.2 ij.1 (1 : 𝕜) := by
  have h' : g * g' = 1 := mul_eq_one_comm.mp h
  have := congrArg (LinearMap.lTensor (Matrix m m 𝕜) (LinearMap.mulLeftRight 𝕜 (g, g')))
    (sum_mul_single_mul_tmul g g')
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mulLeftRight_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [← mul_assoc, ← mul_assoc, h', one_mul, mul_assoc, h', mul_one]

/-- Conjugation `Y ↦ g Y g'` on `𝔰𝔩_n` by a matrix `g` with left inverse `g'`. -/
def slConj (g g' : Matrix m m 𝕜) (h : g' * g = 1) : sl m 𝕜 →ₗ[𝕜] sl m 𝕜 where
  toFun Y := ⟨g * (Y : Matrix m m 𝕜) * g', by
    show Matrix.trace (g * (Y : Matrix m m 𝕜) * g') = 0
    rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]
    exact Y.2⟩
  map_add' X Y := by
    ext : 1
    simp only [AddMemClass.coe_add, mul_add, add_mul]
  map_smul' c X := by
    ext : 1
    simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp]
theorem val_slConj (g g' : Matrix m m 𝕜) (h : g' * g = 1) (Y : sl m 𝕜) :
    (slConj g g' h Y : Matrix m m 𝕜) = g * (Y : Matrix m m 𝕜) * g' :=
  rfl

end MatrixTensor

section Projection

variable [Field 𝕜] [CharZero 𝕜]

/-- `X - (tr X / n) • 1` has trace zero (for `n = 0` every trace is zero). -/
theorem trace_sub_trace_div_smul_one (X : Matrix m m 𝕜) :
    Matrix.trace (X - (Matrix.trace X / Fintype.card m) • (1 : Matrix m m 𝕜)) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [Matrix.trace]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

variable (𝕜 m) in
/-- The projection `P(X) = X - (tr X / n) • 1` of `𝔤𝔩_n` onto `𝔰𝔩_n`, `n` the size of the
matrices. -/
def slProjection : Matrix m m 𝕜 →ₗ[𝕜] sl m 𝕜 where
  toFun X := ⟨X - (Matrix.trace X / Fintype.card m) • (1 : Matrix m m 𝕜),
    trace_sub_trace_div_smul_one X⟩
  map_add' X Y := by
    ext : 1
    simp only [Matrix.trace_add, add_div, add_smul, AddMemClass.coe_add]
    abel
  map_smul' c X := by
    ext : 1
    simp only [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply,
      SetLike.val_smul, smul_sub]

@[simp]
theorem val_slProjection (X : Matrix m m 𝕜) :
    (slProjection 𝕜 m X : Matrix m m 𝕜) =
      X - (Matrix.trace X / Fintype.card m) • (1 : Matrix m m 𝕜) :=
  rfl

/-- `P` is the identity on `𝔰𝔩_n`. -/
theorem slProjection_val (X : sl m 𝕜) : slProjection 𝕜 m (X : Matrix m m 𝕜) = X := by
  ext : 1
  have hX : Matrix.trace (X : Matrix m m 𝕜) = 0 := X.2
  simp [hX]

/-- `P` intertwines the adjoint action of `𝔰𝔩_n` on `𝔤𝔩_n` and on `𝔰𝔩_n`. -/
theorem lie_slProjection (x : sl m 𝕜) (Y : Matrix m m 𝕜) :
    ⁅x, slProjection 𝕜 m Y⁆ = slProjection 𝕜 m ⁅(x : Matrix m m 𝕜), Y⁆ := by
  have ht : Matrix.trace ⁅(x : Matrix m m 𝕜), Y⁆ = 0 :=
    LieAlgebra.matrix_trace_commutator_zero _ _ _ _
  ext : 1
  rw [LieSubalgebra.coe_bracket, val_slProjection, val_slProjection, ht, zero_div, zero_smul,
    sub_zero, Ring.lie_def, Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  abel

/-- `P` commutes with conjugation. -/
theorem slConj_slProjection (g g' : Matrix m m 𝕜) (h : g' * g = 1) (Y : Matrix m m 𝕜) :
    slConj g g' h (slProjection 𝕜 m Y) = slProjection 𝕜 m (g * Y * g') := by
  have h' : g * g' = 1 := mul_eq_one_comm.mp h
  have htr : Matrix.trace (g * Y * g') = Matrix.trace Y := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]
  ext : 1
  simp only [val_slConj, val_slProjection, htr, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, h']

end Projection

section Casimir

variable [Field 𝕜] [CharZero 𝕜]

variable (𝕜 m) in
/-- The left factors `P(E_{ij})` of the Casimir tensor `∑_{i,j} P(E_{ij}) ⊗ P(E_{ji})` of
`𝔰𝔩_n` for the trace form. -/
def slCasimirLeft (ij : m × m) : sl m 𝕜 :=
  slProjection 𝕜 m (Matrix.single ij.1 ij.2 1)

variable (𝕜 m) in
/-- The right factors `P(E_{ji})` of the Casimir tensor `∑_{i,j} P(E_{ij}) ⊗ P(E_{ji})` of
`𝔰𝔩_n` for the trace form. -/
def slCasimirRight (ij : m × m) : sl m 𝕜 :=
  slProjection 𝕜 m (Matrix.single ij.2 ij.1 1)

/-- The Casimir tensor of `𝔰𝔩_n` is symmetric. -/
theorem sum_slCasimir_tmul_symm :
    ∑ ij : m × m, slCasimirLeft 𝕜 m ij ⊗ₜ[𝕜] slCasimirRight 𝕜 m ij =
      ∑ ij : m × m, slCasimirRight 𝕜 m ij ⊗ₜ[𝕜] slCasimirLeft 𝕜 m ij :=
  Fintype.sum_equiv (Equiv.prodComm m m) _ _ fun _ => rfl

/-- The Casimir tensor of `𝔰𝔩_n` is `𝔰𝔩_n`-invariant. -/
theorem sum_slCasimir_lie_tmul (x : sl m 𝕜) :
    ∑ ij : m × m, (⁅x, slCasimirLeft 𝕜 m ij⁆ ⊗ₜ[𝕜] slCasimirRight 𝕜 m ij +
      slCasimirLeft 𝕜 m ij ⊗ₜ[𝕜] ⁅x, slCasimirRight 𝕜 m ij⁆) = 0 := by
  have := congrArg (TensorProduct.map (slProjection 𝕜 m) (slProjection 𝕜 m))
    (sum_lie_single_tmul_add (x : Matrix m m 𝕜))
  simp only [map_sum, map_add, TensorProduct.map_tmul, map_zero] at this
  simpa only [slCasimirLeft, slCasimirRight, lie_slProjection] using this

/-- The Casimir tensor of `𝔰𝔩_n` is invariant under conjugation by invertible matrices. -/
theorem sum_slConj_slCasimir_tmul (g g' : Matrix m m 𝕜) (h : g' * g = 1) :
    ∑ ij : m × m, slConj g g' h (slCasimirLeft 𝕜 m ij) ⊗ₜ[𝕜]
        slConj g g' h (slCasimirRight 𝕜 m ij) =
      ∑ ij : m × m, slCasimirLeft 𝕜 m ij ⊗ₜ[𝕜] slCasimirRight 𝕜 m ij := by
  have := congrArg (TensorProduct.map (slProjection 𝕜 m) (slProjection 𝕜 m))
    (sum_conj_single_tmul g g' h)
  simp only [map_sum, TensorProduct.map_tmul] at this
  simpa only [slCasimirLeft, slCasimirRight, slConj_slProjection] using this

variable {V : Type uV} [AddCommGroup V] [Module 𝕜 V]

/-- The Casimir operator `Ω_π = ∑_{i,j} π(P(E_{ij})) π(P(E_{ji}))` of a representation `π` of
`𝔰𝔩_n`, for the trace form. -/
def slCasimir (π : sl m 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 V) : Module.End 𝕜 V :=
  casimirOperator (slCasimirLeft 𝕜 m) (slCasimirRight 𝕜 m) π

/-- The Casimir operator commutes with the representation. -/
theorem slCasimir_commute (π : sl m 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 V) (x : sl m 𝕜) :
    π x * slCasimir π = slCasimir π * π x := by
  have h := sum_slCasimir_lie_tmul (𝕜 := 𝕜) (m := m)
  unfold slCasimir
  exact casimirOperator_commute h π x

/-- The Casimir operator is unchanged when every `π(X)` is replaced by `π(g X g')`. -/
theorem slCasimir_conj (π : sl m 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 V) (g g' : Matrix m m 𝕜)
    (h : g' * g = 1) :
    ∑ ij : m × m, π (slConj g g' h (slCasimirLeft 𝕜 m ij)) *
        π (slConj g g' h (slCasimirRight 𝕜 m ij)) = slCasimir π :=
  sum_bilinear_eq_of_sum_tmul_eq
    ((LinearMap.mul 𝕜 (Module.End 𝕜 V)).compl₁₂ (π : sl m 𝕜 →ₗ[𝕜] Module.End 𝕜 V)
      (π : sl m 𝕜 →ₗ[𝕜] Module.End 𝕜 V)) (sum_slConj_slCasimir_tmul g g' h)

end Casimir

end Langlands.Archimedean
