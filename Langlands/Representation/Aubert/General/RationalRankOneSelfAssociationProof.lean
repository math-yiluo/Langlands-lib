import Langlands.Representation.Aubert.General.RationalRankOneMaximalLeviBridge
import Langlands.Representation.Exponents.MaximalLeviSupercuspidalReducibilityProof

/-! # Rational rank-one self-association: proof

The rank-one calculation in Aubert 1995, proof of Corollary 1.10(b) (printed
p. 2183), takes place in the self-associate case of Casselman 1995, §7.1.
This module proves the corresponding implication from reducibility on actual
rational points, `RationalRankOneSelfAssociationStatement`, by applying
`rationalRankOneSelfAssociation_of_maximalLeviSupercuspidalReducibility` to the
proof `maximalLeviSupercuspidalReducibility` of Renard VII.1.3.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- The self-association step of Aubert 1995, proof of Corollary 1.10(b), for
the actual standard rational-point families of every connected reductive group
over every nonarchimedean local field: for a maximal standard
`J = univ.erase α` and an irreducible finite-length inside-Levi cuspidal `σ` on
`levi i ν J` whose actual normalized induction is reducible,
`associatedSubset actual J = J`, and every normalizer lift of
`longestRep actual J` normalizes `levi i ν J`. Renard VII.1.3 is used with
Levi carriers in universe `max (u + 1) v`. -/
theorem rationalRankOneSelfAssociation :
    RationalRankOneSelfAssociationStatement.{u, v} :=
  rationalRankOneSelfAssociation_of_maximalLeviSupercuspidalReducibility.{u, v}
    RepresentedParabolic.maximalLeviSupercuspidalReducibility.{u, max (u + 1) v}

end Langlands.Aubert.General.RationalPointFamily
