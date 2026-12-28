import Langlands.GroupScheme.Lie.RootOrbitReconstruction
import Langlands.Endoscopy.TransferFactor.Toral
import Mathlib.LinearAlgebra.Projection

/-! # Splitting a rational Lie space at the zero weight -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor
open scoped Classical

universe u

/-- The zero and nonzero weight sums descend to complementary rational
subspaces, whose images span the two geometric summands separately. -/
def FixedWeightSplittingStatement : Prop :=
  ∀ {F K X V L : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
    [AddCommGroup V] [Module F V] [AddCommGroup L] [Module K L]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    ∀ U : X → Submodule K L, DirectSum.IsInternal U →
    (∀ α, α ≠ 0 → U α ≠ ⊥ → α ∈ R) → ∀ τ : (K ≃ₐ[F] K) → L ≃+ L,
    (∀ σ α, ∀ x ∈ U α, τ σ x ∈ U (ρ σ α)) →
    letI : Module F L := Module.compHom L (algebraMap F K)
    letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    ∀ ι : V →ₗ[F] L, Function.Injective ι →
      (∀ x, x ∈ Set.range ι ↔ ∀ σ, τ σ x = x) → Submodule.span K (Set.range ι) = ⊤ →
      let A := U 0
      let B := ⨆ α : R, U α
      let S := (A.restrictScalars F).comap ι
      let W := (B.restrictScalars F).comap ι
      IsCompl S W ∧ Submodule.span K (Set.range (ι.comp S.subtype)) = A ∧
        Submodule.span K (Set.range (ι.comp W.subtype)) = B

end Langlands.Endoscopy.Tempered
