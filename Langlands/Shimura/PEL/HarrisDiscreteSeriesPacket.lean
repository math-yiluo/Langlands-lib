import Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction
import Langlands.Shimura.PEL.HarrisDiscreteSeriesExistence
import Langlands.Shimura.PEL.HarrisDiscreteSeriesFiniteness

/-! # The Harris discrete-series packet

This file proves `HarrisDiscreteSeriesPacketStatement`: for an irreducible
coefficient with central character `χ` and a Haar measure on the norm-one slice,
the essentially discrete-series representations with central character `χ⁻¹` and
the infinitesimal character of the contragredient coefficient form a nonempty
finite set of equivalence classes. The proof applies
`harrisDiscreteSeriesPacketReduction` to the existence theorem
`harrisDiscreteSeriesExistence` and the finiteness theorem
`harrisDiscreteSeriesFiniteness`. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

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
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The discrete-series packet of the Harris similitude group at the dual
infinitesimal character: a nonempty finite family of packet members, pairwise
inequivalent, to one of which every packet member is equivalent. -/
theorem harrisDiscreteSeriesPacket [FiniteDimensional L W] :
    HarrisDiscreteSeriesPacketStatement.{u,v,w,a,h} D C ρ :=
  harrisDiscreteSeriesPacketReduction D C ρ (harrisDiscreteSeriesExistence D C ρ)
    (harrisDiscreteSeriesFiniteness D C ρ)

end Langlands.Shimura.KottwitzReal
