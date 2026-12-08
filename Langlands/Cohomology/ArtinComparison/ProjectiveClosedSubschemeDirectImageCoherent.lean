import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotient

/-! # Holomorphic vector bundles on closed subschemes of projective space, extended by zero,
are coherent -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

/-- **Extension by zero of a holomorphic vector bundle on a closed subscheme of complex
projective space is coherent.** Let `i : X ⟶ ℙⁿ` be a closed immersion of complex schemes with
`X` reduced. For every finite locally free sheaf of modules `M` over the holomorphic functions on
the complex points of `X`, the direct image of `M` along the map of complex points
`X(ℂ) ⟶ ℙⁿ(ℂ)` is a coherent sheaf of modules over the holomorphic functions on `ℙⁿ(ℂ)`. -/
def ProjectiveClosedSubschemeDirectImageCoherentStatement : Prop :=
  ∀ (n : ℕ) (X : Over (Spec (.of ℂ))) [IsReduced X.left]
    (i : X ⟶ complexProjectiveSpace n complexBasePoint), IsClosedImmersion i.left →
    ∀ M : SheafOfModules.{0} (complexHolomorphicRings X), IsFiniteLocallyFreeModule M →
      ((complexModulePushforward i).obj M).IsCoherent

end Langlands.Cohomology.ArtinComparison
