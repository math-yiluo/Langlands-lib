import Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceProof
import Langlands.Global.UnitarySimilitudeInnerTwistCovolume
import Langlands.Shimura.PEL.HarrisKottwitzPseudoStabilizationFromCovolumes

/-! # Kottwitz's pseudo-stabilization of Harris automorphic traces -/

open Algebra NumberField Langlands.Global

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

/-- At a fixed finite part, the two real test functions in the Harris
pseudo-stabilization statement have equal multiplicity-weighted traces. -/
theorem harrisKottwitzPseudoStabilization
    {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
    {W : Type a} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    [FiniteDimensional L W] :
    HarrisKottwitzPseudoStabilizationStatement.{u,v,w,a,h} D C ρ :=
  harrisKottwitzPseudoStabilization_fromCovolumes.{u,v,w,a,h} D C ρ
    unitarySimilitudeInnerTwistCovolume similitudeCongruenceVolumeOrderIndependence

end Langlands.Shimura.KottwitzReal
