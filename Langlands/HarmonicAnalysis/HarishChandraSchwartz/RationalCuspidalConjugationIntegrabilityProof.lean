import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConjugationIntegrabilityAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalConjugationBoundProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Waldspurger VIII.3.2 on the actual compatible split-central quotient -/

universe u

namespace Langlands.HarishChandraSchwartz

/-- Waldspurger's Corollary VIII.3.2 on actual rational points: for every
nonarchimedean local field, connected reductive group, maximal split torus,
generic cocharacter, structural subgroup with the simultaneous standard basis,
compact open Iwasawa subgroup, closed matrix realization and actual split
component, and for every group Haar measure, right-invariant central Haar
measure and compatible quotient measure on `A_G(F)\G(F)`, and for every
intrinsic cuspidal Schwartz `f₁` and Schwartz `f₂`, the function
`g ↦ f₁(h g h⁻¹) f₂(g)` is integrable for every conjugator `h`, and the
pairing `h ↦ ∫ f₁(h g h⁻¹) f₂(g) dg`, descended to the quotient, is Bochner
integrable there. -/
theorem rationalCuspidalConjugationIntegrability :
    RationalCuspidalConjugationIntegrabilityStatement.{u} :=
  rationalCuspidalConjugationIntegrability_of_bound_and_jointSpecialCompactBasis.{u}
    rationalCuspidalConjugationBound.{u}
    Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{u}

end Langlands.HarishChandraSchwartz
