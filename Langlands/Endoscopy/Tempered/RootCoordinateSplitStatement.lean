import Langlands.Endoscopy.TransferFactor.Toral
import Mathlib.FieldTheory.Galois.Infinite

/-! # Splitting rational vectors by Galois-stable root blocks -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor

/-- An equivariant separating family in full dimension lifts a partition of
its index set to complementary rational subspaces of the expected dimensions. -/
def RootCoordinateSplitStatement : Prop :=
  ∀ {F K X V : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    [AddCommGroup X] [DecidableEq X] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R S T : Finset X),
    IsGaloisRootSet ρ R → IsGaloisRootSet ρ S → IsGaloisRootSet ρ T →
    R = S ∪ T → Disjoint S T →
    ∀ P : X → V →ₗ[F] K,
      (∀ α ∈ R, ∀ (σ : K ≃ₐ[F] K) v, P (ρ σ α) v = σ (P α v)) →
      (∀ v, (∀ α ∈ R, P α v = 0) → v = 0) → Module.finrank F V = R.card →
      ∃ U W : Submodule F V, IsCompl U W ∧
        Module.finrank F U = S.card ∧ Module.finrank F W = T.card ∧
        (∀ u : U, ∀ α ∈ T, P α u = 0) ∧ (∀ w : W, ∀ α ∈ S, P α w = 0) ∧
        (∀ u : U, (∀ α ∈ S, P α u = 0) → u = 0) ∧
        (∀ w : W, (∀ α ∈ T, P α w = 0) → w = 0)

end Langlands.Endoscopy.Tempered
