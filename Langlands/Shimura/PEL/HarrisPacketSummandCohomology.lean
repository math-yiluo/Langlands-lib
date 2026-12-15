import Langlands.Shimura.PEL.HarrisPacketSummandLowestTypeReduction
import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeProof

/-! # Relative Lie algebra cohomology of a Harris discrete-series summand -/

open Algebra NumberField Module

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- An irreducible summand of a Harris packet member has relative Lie algebra cohomology
with the given coefficient of dimension one in degree `n - 1` and zero in every other degree
(Borel–Wallach II.5.3, in the form used by Kottwitz, 1992, p. 659). -/
theorem harrisPacketSummandCohomology
    {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    [FiniteDimensional L W] :
    HarrisPacketSummandCohomologyStatement.{u,v,w,a,h} D C coeff :=
  harrisPacketSummandCohomology_of_lowestKType D C coeff
    (Langlands.RealReductive.Bridge.harrisDiscreteSeriesLowestKType D C coeff)

end Langlands.Shimura.KottwitzReal
