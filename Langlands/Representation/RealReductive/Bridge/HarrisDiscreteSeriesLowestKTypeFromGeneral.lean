import Langlands.Representation.RealReductive.Bridge.HarrisPacketLowestKTypeMatrixReduction
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixLowestKTypeFromDistinguished
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryLowestKType

/-! # The lowest compact type of a Harris summand from the general discrete-series statements -/

noncomputable section

open Algebra NumberField Module MeasureTheory
open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local instance : Fintype (E →+* ℝ) := Fintype.ofFinite (E →+* ℝ)

/-- **The lowest compact type of a Harris packet summand from the general statements.** The
general lowest `K`-type statement (Borel–Wallach II.5.2) and Harish-Chandra's parametrization of
the discrete series, both for `U(n - 1, 1)` presented as `clozelNoncompactUnitary n`, imply
`HarrisDiscreteSeriesLowestKTypeStatement D C coeff`. -/
def HarrisDiscreteSeriesLowestKTypeFromGeneralStatement : Prop :=
  DiscreteSeriesLowestKTypeStatement.{0, 0, h} (clozelNoncompactUnitary n) →
    DiscreteSeriesParametrizationStatement.{0, 0, h} (clozelNoncompactUnitary n) →
      HarrisDiscreteSeriesLowestKTypeStatement.{u, v, w, a, h} D C coeff

theorem harrisDiscreteSeriesLowestKType_of_general :
    HarrisDiscreteSeriesLowestKTypeFromGeneralStatement.{u, v, w, a, h} D C coeff :=
  fun hLow hPar => harrisDiscreteSeriesLowestKType_of_matrix D C coeff
    (harrisMatrixDiscreteSeriesLowestKType_of_distinguished C.distinguished
      (harrisDistinguishedDiscreteSeriesLowestKType_of_general hLow hPar))

end Langlands.RealReductive.Bridge
