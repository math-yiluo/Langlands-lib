import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Reading the Levi factor from conjugation on root matrices -/

namespace Langlands.Endoscopy.GenericIntertwining

open LiftScalar

universe t u v

/-- On an absolute root basis, every matrix entry of a root vector has
that root as its row weight minus its column weight. The parameter acts
by the transported diagram operator followed by upper triangular
conjugation. The torus point is read on the standard coordinates. -/
def LeviRootMatricesStatement : Prop :=
  ∀ {T : Type t} [AddCommGroup T] {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type v} [AddCommGroup Z] [Module ℂ Z] {n : ℕ}
    (A : Module.End ℂ Y) (P : Z ≃ₗ[ℂ] Z) (j : Z ≃ₗ[ℂ] Y)
    (τ : T →+ Additive ℂˣ) (s : Finset T) (B : Module.Basis ↥s ℂ Y)
    (ξ : Fin n → T) (read : Y →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ), Function.Injective read →
    (∀ a : ↥s, ∀ i k, read (B a) i k ≠ 0 → ξ i - ξ k = a.val) →
  ∀ U : Matrix.GeneralLinearGroup (Fin n) ℂ, U.val.IsUpperTriangular →
    (∀ i, U.val i i = ((τ (ξ i)).toMul : ℂ)) →
    (∀ x, read (A x) = U.val * read (j (P (j.symm x))) * (U⁻¹).val) →
    LeviPart A P.toLinearMap τ s

end Langlands.Endoscopy.GenericIntertwining
