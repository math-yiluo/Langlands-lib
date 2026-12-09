import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeGroupProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeLieProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeFunctionProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationBridgeProof

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w h h'

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The four comparisons between the Harris similitude group and its real reductive realization. -/
theorem harrisSimilitudeBridge : HarrisSimilitudeBridgeStatement.{u, v, w, h, h'} D C :=
  ⟨harrisSimilitudeGroupBridge D C, harrisSimilitudeLieBridge D C,
    harrisSimilitudeFunctionBridge D C, harrisSimilitudeRepresentationBridge D C⟩

end Langlands.RealReductive.Bridge
