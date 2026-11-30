import Langlands.Representation.Exponents.SupercuspidalFiniteTypeNoetherianReduction
import Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingReduction
import Langlands.Representation.CuspidalSupport.RationalSummandSmallProgeneratorReduction
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceReduction
import Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelFiniteRestrictionProof
import Langlands.Representation.CuspidalSupport.RationalSummandEndNoetherianProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelTwistEquivalenceProof
import Langlands.Representation.CuspidalSupport.RationalCompactRestrictionInertiaDecompositionProof
import Langlands.Representation.Aubert.General.RationalCuspidalCompactRestrictionProof
import Langlands.Representation.Exponents.LeviJacquetFiniteTypeProof
import Langlands.Representation.Exponents.FiniteProperParabolicSupercuspidalTestProof

/-! # The category of smooth representations is Noetherian: proof

Renard 2026, VI.7.5, Proposition (printed p.186 / PDF p.192), for every actual connected
reductive group over a nonarchimedean local field and every carrier universe: the category
of smooth complex representations of `G(F)` is Noetherian in the sense of Appendix A.I.3.

The proof applies the reduction `smoothRepNoetherianCategory_of_blockInputs` and supplies
each of its inputs by a theorem of the Library, in carrier universe `max u v`. The
condition (KF) of VI.3.4 is `CuspidalSupport.rationalNormKernelFixedLevelFiniteness`, and
the existence of one geometric special vertex at which the special compact subgroup, the
Iwasawa products, the Cartan comparison and a simultaneous compact open basis hold together
is `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.7.5, Proposition: for every actual connected reductive group `G` over a
nonarchimedean local field, the category of smooth complex representations of `G(F)`
(carriers in an arbitrary universe `v`) is Noetherian in Renard's sense (Appendix A.I.3). -/
theorem smoothRepNoetherianCategory : SmoothRepNoetherianCategoryStatement.{u, v} :=
  smoothRepNoetherianCategory_of_blockInputs
    GroupScheme.standardCocharacter
    GroupScheme.relativeRootSystem
    (CuspidalSupport.rationalCuspidalInertiaDecomposition_of_jointBasis
      CuspidalSupport.rationalCompactRestrictionInertiaDecomposition
      Aubert.General.rationalCuspidalCompactRestriction
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence)
    (CuspidalSupport.rationalCuspidalInertiaFiniteness_of_jointBasis
      CuspidalSupport.rationalNormKernelFixedLevelFiniteness
      CuspidalSupport.rationalNormKernelTwistEquivalence
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence)
    CuspidalSupport.rationalNormKernelFiniteRestriction
    (CuspidalSupport.rationalSummandHomEquivalence_of_smallProgenerator
      (CuspidalSupport.rationalSummandSmallProgenerator_of_jointBasis
        BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
        CuspidalSupport.rationalNormKernelFiniteRestriction
        CuspidalSupport.rationalNormKernelTwistEquivalence))
    CuspidalSupport.rationalSummandEndNoetherian
    leviJacquetFiniteType
    (representedCuspidalRemainderSplitting_of_fixedLevelFiniteness
      CuspidalSupport.rationalNormKernelFixedLevelFiniteness
      GroupScheme.parabolicDynamic GroupScheme.smoothMaximalSplitTorusConjugacy
      GroupScheme.standardCocharacter GroupScheme.relativeRootSystem
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence)
    finiteProperParabolicSupercuspidalTest

end Langlands.Aubert.General.RepresentedParabolic
