import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceL1
import Langlands.Stabilization.Global.FiniteSlices
import Langlands.TraceFormula.AdelicSplitMeasure

/-! # Separating one place in the adelic Haar norm -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- A one-place approximation retaining the actual symmetric slice operation. -/
def AdelicSlicesStatement : Prop :=
  CompactSlicesStatement → SliceL1Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (v : Place F) (f : AdelicGroupPoints F G → ℂ), Continuous f → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∃ g ∈ Submodule.span ℂ {g | ∃ x y, g = sliceProduct v f f x y},
      (∫ p, ‖f p - g p‖ ∂Measure.haar) < ε

end Langlands.Endoscopy.GlobalPacket.Exhaustion
