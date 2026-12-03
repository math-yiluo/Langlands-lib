import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic

/-! # The product with a conjugate after scalar extension -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

variable {L : Type*} [Field L] [CharZero L]
  (τ : L ≃ₐ[ℚ] L) (hτ : Function.Involutive τ)
  (hfix : ∀ x : L, τ x = x → ∃ q : ℚ, algebraMap ℚ L q = x)

include hτ hfix in
private theorem average_mem_scalarRange (x : L) :
    (1 / 2 : ℚ) • (x + τ x) ∈ LinearMap.range (Algebra.linearMap ℚ L) := by
  apply hfix
  change τ.toLinearEquiv ((1 / 2 : ℚ) • (x + τ x)) = _
  rw [map_smul]
  change (1 / 2 : ℚ) • τ (x + τ x) = _
  rw [map_add, hτ x, add_comm]

private def rationalProjection : L →ₗ[ℚ] ℚ :=
  let e := LinearEquiv.ofInjective (Algebra.linearMap ℚ L) (algebraMap ℚ L).injective
  e.symm.toLinearMap.comp
    (((1 / 2 : ℚ) • (LinearMap.id + τ.toLinearEquiv.toLinearMap)).codRestrict
      _ (fun x => by
        simpa only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
          AlgEquiv.toLinearEquiv_apply, LinearEquiv.coe_coe] using
          average_mem_scalarRange τ hτ hfix x))

private theorem algebraMap_rationalProjection (x : L) :
    algebraMap ℚ L (rationalProjection τ hτ hfix x) = (1 / 2 : ℚ) • (x + τ x) := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap ℚ L) (algebraMap ℚ L).injective
  let y : LinearMap.range (Algebra.linearMap ℚ L) :=
    ⟨_, average_mem_scalarRange τ hτ hfix x⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

variable (B : Type*) [CommRing B] [Algebra ℚ B]

/-- Extend the involution of the quadratic coefficient field to a test algebra. -/
def tensorConjugation : B ⊗[ℚ] L →ₐ[B] B ⊗[ℚ] L :=
  Algebra.TensorProduct.map (AlgHom.id B B) τ.toAlgHom

@[simp] theorem tensorConjugation_tmul (b : B) (x : L) :
    tensorConjugation τ B (b ⊗ₜ[ℚ] x) = b ⊗ₜ[ℚ] τ x := rfl

include hτ in
theorem tensorConjugation_involutive : Function.Involutive (tensorConjugation τ B) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => rw [tensorConjugation_tmul, tensorConjugation_tmul, hτ]
  | add z w hz hw => simp only [map_add, hz, hw]

private def tensorProjection : B ⊗[ℚ] L →ₗ[B] B :=
  (TensorProduct.AlgebraTensorModule.rid ℚ B B).toLinearMap.comp
    ((rationalProjection τ hτ hfix).baseChange B)

private theorem algebraMap_tensorProjection (z : B ⊗[ℚ] L) :
    algebraMap B (B ⊗[ℚ] L) (tensorProjection τ hτ hfix B z) =
      (1 / 2 : ℚ) • (z + tensorConjugation τ B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    change (rationalProjection τ hτ hfix x • b) ⊗ₜ[ℚ] (1 : L) =
      (1 / 2 : ℚ) • ((b ⊗ₜ[ℚ] x) + (b ⊗ₜ[ℚ] τ x))
    rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one,
      algebraMap_rationalProjection, TensorProduct.tmul_smul, TensorProduct.tmul_add]
  | add z w hz hw =>
    simp only [map_add, hz, hw, smul_add]
    abel

include hτ hfix in
private theorem algebraMap_tensorProjection_of_fixed {z : B ⊗[ℚ] L}
    (hz : tensorConjugation τ B z = z) :
    algebraMap B (B ⊗[ℚ] L) (tensorProjection τ hτ hfix B z) = z := by
  rw [algebraMap_tensorProjection, hz, ← two_smul ℚ z, smul_smul]
  norm_num

/-- The product with the conjugate, descended to the test algebra. -/
def conjugateNorm : B ⊗[ℚ] L →* B where
  toFun z := tensorProjection τ hτ hfix B (z * tensorConjugation τ B z)
  map_one' := by
    apply Algebra.TensorProduct.includeLeft_injective (S := B) (algebraMap ℚ L).injective
    change algebraMap B (B ⊗[ℚ] L) (tensorProjection τ hτ hfix B _) = 1
    rw [algebraMap_tensorProjection_of_fixed τ hτ hfix B]
    · simp
    · simp
  map_mul' z w := by
    apply Algebra.TensorProduct.includeLeft_injective (S := B) (algebraMap ℚ L).injective
    change algebraMap B (B ⊗[ℚ] L) (tensorProjection τ hτ hfix B
      ((z * w) * tensorConjugation τ B (z * w))) =
        algebraMap B (B ⊗[ℚ] L)
          (tensorProjection τ hτ hfix B (z * tensorConjugation τ B z) *
            tensorProjection τ hτ hfix B (w * tensorConjugation τ B w))
    have hf (x : B ⊗[ℚ] L) :
        tensorConjugation τ B (x * tensorConjugation τ B x) = x * tensorConjugation τ B x := by
      rw [map_mul, tensorConjugation_involutive τ hτ B, mul_comm]
    rw [algebraMap_tensorProjection_of_fixed τ hτ hfix B (hf _),
      (algebraMap B (B ⊗[ℚ] L)).map_mul, algebraMap_tensorProjection_of_fixed τ hτ hfix B (hf z),
      algebraMap_tensorProjection_of_fixed τ hτ hfix B (hf w), map_mul (tensorConjugation τ B)]
    ac_rfl

theorem algebraMap_conjugateNorm (z : B ⊗[ℚ] L) :
    algebraMap B (B ⊗[ℚ] L) (conjugateNorm τ hτ hfix B z) =
      z * tensorConjugation τ B z := by
  apply algebraMap_tensorProjection_of_fixed τ hτ hfix B
  rw [map_mul, tensorConjugation_involutive τ hτ B, mul_comm]

/-- The descended conjugate norm commutes with a map of coefficient algebras. -/
theorem conjugateNorm_naturality {B' : Type*} [CommRing B'] [Algebra ℚ B']
    (f : B →ₐ[ℚ] B') (z : B ⊗[ℚ] L) :
    conjugateNorm τ hτ hfix B' (Algebra.TensorProduct.map f (AlgHom.id ℚ L) z) =
      f (conjugateNorm τ hτ hfix B z) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id ℚ L)
  have hscalar (b : B) : g (algebraMap B (B ⊗[ℚ] L) b) =
      algebraMap B' (B' ⊗[ℚ] L) (f b) := rfl
  have hcomm (z : B ⊗[ℚ] L) :
      g (tensorConjugation τ B z) = tensorConjugation τ B' (g z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  apply Algebra.TensorProduct.includeLeft_injective (S := B') (algebraMap ℚ L).injective
  change algebraMap B' (B' ⊗[ℚ] L) (conjugateNorm τ hτ hfix B' (g z)) =
    algebraMap B' (B' ⊗[ℚ] L) (f (conjugateNorm τ hτ hfix B z))
  rw [algebraMap_conjugateNorm, ← hscalar, algebraMap_conjugateNorm, map_mul, hcomm]

end Langlands.Algebra
