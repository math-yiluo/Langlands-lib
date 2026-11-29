import Langlands.Representation.Aubert.General.RationalRankOneLengthTwoReduction
import Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof

/-! # Rational rank-one length two: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The length-two step of Aubert 1995, proof of Corollary 1.10(b), for the
actual standard rational-point families of every connected reductive group
over every nonarchimedean local field: for a maximal standard
`J = univ.erase α` and an irreducible finite-length inside-Levi cuspidal `σ`
on `levi i ν J` whose actual normalized induction is reducible, that
induction has two actual finite-length irreducible factors in an actual short
exact sequence (`HasTwoConstituents`). The reduction to cuspidal
Jacquet-factor extraction is applied to the proof of extraction. -/
theorem rationalRankOneLengthTwo : RationalRankOneLengthTwoStatement.{u, v} :=
  rationalRankOneLengthTwo_of_extraction.{u, v}
    rationalCuspidalJacquetFactorExtraction.{u, v}

end Langlands.Aubert.General.RationalPointFamily
