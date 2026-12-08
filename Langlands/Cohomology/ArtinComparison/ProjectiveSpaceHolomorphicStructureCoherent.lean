import Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceModuleDirectImageComparison

/-! # Coherence of the holomorphic structure sheaf of complex projective space -/

namespace Langlands.Cohomology.ArtinComparison

/-- Oka's coherence theorem on complex projective space. For every `n`, the sheaf of
holomorphic functions on the complex points of `ℙⁿ_ℂ`, viewed as a module over itself,
is coherent. -/
def ProjectiveSpaceHolomorphicStructureCoherentStatement : Prop :=
  ∀ n : ℕ, (SheafOfModules.unit
    (complexHolomorphicRings (complexProjectiveSpace n complexBasePoint))).IsCoherent

end Langlands.Cohomology.ArtinComparison
