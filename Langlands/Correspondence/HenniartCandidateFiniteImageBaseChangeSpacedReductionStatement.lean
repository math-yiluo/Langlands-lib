import Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement
import Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement
import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerReductionStatement
import Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement

/-!
# Global inputs for finite-image cyclic base-change compatibility, spaced Proposition 4.8 data

A conditional statement: seven named global inputs imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`, which says that
candidate existence gives the compatibility `Ch σ = Res σ` under the stable-image
correspondence, for every weak cyclic base change `Ch` certified by σ-lifts and every
irreducible Weil class of finite image.

The inputs are Harris (1998), Proposition 4.8, in the exact-stabilizer form for data with
even real degree and weights at distance at least two, the form obtained from the theorem
of Clozel and Kottwitz with multiplicity of Henniart 2001, §5.5, when it is stated with
the added hypotheses of `Harris1998Theorem12CuspidalMultiplicityStatement`; the totally
complex forms of Henniart (2000), Théorème 2.4, of Corollaire 2.4 with Lemme 2.8, and of
the composite map of 3.8; uniqueness of σ-lifts (Henniart–Lemaire 2011, II.2.9,
Remarque (2)); the support form of the strong cyclic lifting theorem (Arthur–Clozel 1989,
Chapter III, Theorem 5.1); and the monomial cyclic transfer for Hecke characters carrying
that datum, `Global.HenniartMonomialCyclicTransferExactStabilizerStatement`. The
implication is the relative version of the construction of candidates in Henniart (2000),
§§3.3–3.8 and 4.1, followed by the local evaluation of stable images (§§4.1–4.4); it is
not a statement of that paper. Proposition definition only.
-/

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup

/-- Harris (1998), Proposition 4.8, in the exact-stabilizer form for data with even real
degree and weights at distance at least two, the totally complex forms of Henniart (2000),
Théorème 2.4, Corollaire 2.4 with Lemme 2.8, and 3.8, uniqueness of σ-lifts, the support
form of Arthur–Clozel (1989), III.5.1, and the monomial cyclic transfer for Hecke
characters with that datum together imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`.

The universes are those of the local fields (`uK`), of the Weil representation
carriers (`uW`), of the local automorphic carriers (`uV`) and of the global
presentations (`uP`); the number fields of the inputs are in universe `0`. -/
def CandidateFiniteImageBaseChangeSpacedReductionStatement : Prop :=
  Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW} →
  BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV} →
  Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}

end Langlands.Henniart
