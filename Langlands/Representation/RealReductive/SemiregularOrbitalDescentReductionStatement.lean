import Langlands.Representation.RealReductive.CayleySignedDenominatorStatement
import Langlands.Representation.RealReductive.RankOneCentralizerMeasureStatement
import Langlands.Representation.RealReductive.SemiregularOrbitalDescentStatement

/-! # Reduction of simultaneous descent to three comparisons -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Centralizer descent and the two normalization comparisons suffice to construct
one test for the two invariant integrals. -/
def SemiregularOrbitalDescentReductionStatement : Prop :=
  CartanCentralizerDescentStatement.{u,v} →
  RankOneCentralizerMeasureStatement.{u,v} →
  CayleySignedDenominatorStatement.{u,v} →
  SemiregularOrbitalDescentStatement.{u,v}

end Langlands.RealReductive
