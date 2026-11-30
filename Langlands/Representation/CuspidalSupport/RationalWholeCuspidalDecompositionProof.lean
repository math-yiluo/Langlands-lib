import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalComponents
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionStatement
import Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction
import Langlands.Representation.Aubert.General.RationalCuspidalCompactRestrictionProof
import Langlands.Representation.Aubert.General.RationalCompactRestrictionCuspidalProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-!
# Renard VI.3.5: the whole smooth category splits into cuspidal and remaining factors

The entire category of smooth complex representations of the rational points of
a connected reductive group over a nonarchimedean local field is the
decomposition of its all-cuspidal-subquotient factor and its factor without a
nonzero cuspidal subquotient. The components are the range and kernel of the
compact-type projector of the actual norm kernel, which exists by condition
(KF); both implications of Renard VI.2.1 identify compact norm-kernel
restriction with proper-standard cuspidality.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open Langlands.GroupScheme Langlands.BruhatTits.SpecialCompact
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.3.5, first decomposition: for every connected reductive group over
a nonarchimedean local field, with an actual maximal split torus, a generic
cocharacter and the published structural premises, the whole category of
smooth complex representations of its rational points decomposes (A.IX) into
the factor whose actual subquotients are all cuspidal and the factor without a
nonzero cuspidal actual subquotient. The field universe `uF` and the
representation-carrier universe `uV` are independent. -/
theorem rationalWholeCuspidalCategoryDecomposition :
    RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV} := by
  intro F _ _ _ _ G hG T i hi
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  let : TopologicalSpace (GroupScheme.rationalPoints G) := rationalPointTopology F G.X
  intro _ _ _ ν hν hStandard hRoots hU
  let := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  obtain ⟨D, x, hspecial, hprops, hbasis, hcover⟩ :=
    rationalSpecialVertexCompactInputs_of_jointBasis jointSpecialCompactBasisExistence
      F G hG T i hi ν hν
  exact rationalWholeCuspidalCategoryDecomposition_of_fixedStrata_of_comparison G
    (rationalNormKernelFixedLevelFiniteness.{uF, uV}
      F G hG T i hi ν hν hStandard hRoots hU) i ν
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν) hU
    (fun A => ⟨rationalCompactRestrictionCuspidal F G hG T i hi ν hν hStandard hRoots hU A,
      rationalCuspidalCompactRestriction F G hG T i hi ν hν hStandard hRoots hU
        D x hspecial hprops hbasis hcover A⟩)

end Langlands.CuspidalSupport
