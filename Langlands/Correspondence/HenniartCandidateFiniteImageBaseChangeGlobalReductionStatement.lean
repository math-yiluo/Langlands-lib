import Langlands.Correspondence.HenniartCandidatePairGlobalizationTCStatement

/-!
# Global inputs for finite-image cyclic base-change compatibility

A conditional statement: the seven named global inputs of
`CertifiedCandidatePairGlobalizationTCStatement` imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`, which says
that candidate existence gives the compatibility `Ch σ = Res σ` under the
stable-image correspondence, for every weak cyclic base change `Ch` certified
by σ-lifts and every irreducible Weil class of finite image. The implication is
the composite of the globalization of compatible candidate pairs with the
local evaluation of stable images (Henniart 2000, §§4.1–4.4). Proposition
definition only.
-/

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup

/-- The exact-stabilizer form of Harris (1998), Proposition 4.8, the totally complex
forms of Henniart (2000), Théorème 2.4, Corollaire 2.4 with Lemme 2.8, and 3.8,
uniqueness of σ-lifts, the support form of Arthur–Clozel (1989), III.5.1, and the
monomial cyclic transfer together imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`: candidate
existence gives compatibility with every weak cyclic base change certified by
σ-lifts on the Weil classes of finite image. -/
def CandidateFiniteImageBaseChangeGlobalReductionStatement : Prop :=
  Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW} →
  BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV} →
  Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP} →
  HenniartMonomialCyclicTransferStatement.{uW, uP} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}

end Langlands.Henniart
