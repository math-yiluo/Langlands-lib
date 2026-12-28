import Langlands.GroupScheme.Lie.RootOrbitReconstruction
import Langlands.Endoscopy.TransferFactor.Toral

/-! # Equivariant root generators from a spanning rational space -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open TransferFactor
open scoped Classical

universe u

/-- A pointwise fixed rational space spanning a finite sum of weight lines
provides equivariant generators even for an infinite Galois group. -/
def RootSpaceDescentStatement : Prop :=
  ∀ {F K X V W : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    ∀ U : X → Submodule K V, DirectSum.IsInternal U → (∀ α ∈ R, Module.finrank K (U α) = 1) →
    ∀ τ : (K ≃ₐ[F] K) → V ≃+ V,
    (∀ σ α, α ∈ R → ∀ x ∈ U α, τ σ x ∈ U (ρ σ α)) →
    letI : Module F V := Module.compHom V (algebraMap F K)
    ∀ emb : W →ₗ[F] V, (∀ σ w, τ σ (emb w) = emb w) →
    Submodule.span K (Set.range emb) = ⨆ α : R, U α →
      R.card ≤ Module.finrank F W ∧ ∃ E : X → V,
        (∀ α ∈ R, E α ∈ U α ∧ E α ≠ 0) ∧
        (∀ α ∈ R, ∀ σ, E (ρ σ α) = τ σ (E α)) ∧
        Submodule.span K (E '' (R : Set X)) = Submodule.span K (Set.range emb)

end Langlands.Endoscopy.Tempered
