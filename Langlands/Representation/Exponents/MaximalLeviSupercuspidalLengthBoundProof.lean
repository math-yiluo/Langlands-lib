import Langlands.Representation.Exponents.MaximalLeviSupercuspidalGeometricReduction
import Langlands.Representation.Exponents.RepresentedCuspidalRemainderSplittingProof

/-! # Renard VI.5.4 and V.4.8: length at most two for maximal-Levi supercuspidal induction

Normalized induction from an irreducible supercuspidal representation of a
maximal rational Levi subgroup has composition length at most two. The proof
applies the reduction `maximalLeviSupercuspidalLengthBound_of_cuspidalSplitting`,
which already uses the proved represented geometric lemma, to the proved
cuspidal/remainder splitting `representedCuspidalRemainderSplitting` (Renard VI.3.5)
at the carrier universe `max u v` of the induced representation.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Renard VI.5.4 with V.4.8: for a maximal proper rational parabolic, normalized
induction of an irreducible supercuspidal representation of its Levi has `repLength`
at most two, in independent field universe `u` and carrier universe `v`. -/
theorem maximalLeviSupercuspidalInductionLengthBound :
    MaximalLeviSupercuspidalInductionLengthBoundStatement.{u, v} :=
  maximalLeviSupercuspidalLengthBound_of_cuspidalSplitting
    representedCuspidalRemainderSplitting.{u, max u v}

end Langlands.Aubert.General.RepresentedParabolic
