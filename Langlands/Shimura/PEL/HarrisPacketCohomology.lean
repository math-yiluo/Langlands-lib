import Langlands.Shimura.PEL.HarrisPacketDecomposition
import Langlands.Shimura.PEL.HarrisPacketSummandCohomology

/-! # Relative Lie algebra cohomology of Harris discrete-series packet members -/

open Algebra NumberField Module

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- For each Harris discrete-series packet member the cohomology dimension is the
component count of the real central quotient in degree `n - 1` and zero in other
degrees (Kottwitz 1992, p. 659 and Borel–Wallach II.5.3). -/
theorem harrisPacketCohomology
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
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    [FiniteDimensional L W] :
    HarrisPacketCohomologyStatement.{u,v,w,a,h} D C ρ :=
  harrisPacketCohomologyReduction D C ρ
    (harrisPacketDecomposition (D := D) (C := C) ρ)
    (harrisPacketSummandCohomology D C ρ)

end Langlands.Shimura.KottwitzReal
