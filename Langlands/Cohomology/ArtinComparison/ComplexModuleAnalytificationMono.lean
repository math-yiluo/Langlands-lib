import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification

/-! # Analytification of modules preserves monomorphisms -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- On a reduced complex scheme `X` locally of finite type, analytification of modules
`F ↦ Fᵃⁿ` preserves monomorphisms. This is the left-exactness half of Serre, *Géométrie
algébrique et géométrie analytique*, n° 9, Proposition 10 a), which follows from the flatness
of the local rings `𝒪_{Xᵃⁿ,x}` over `𝒪_{X,x}` (n° 6, Corollaire 1 to Proposition 3). -/
def ComplexModuleAnalytificationPreservesMonoStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left] [LocallyOfFiniteType X.hom],
    (complexModuleAnalytification X).PreservesMonomorphisms

end Langlands.Cohomology.ArtinComparison
