import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAction
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketValues

/-! # Local trace data for a realized restricted packet -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeData
open Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe v p r g d w

/-- Evaluate the fixed finite tests on the given local actions. -/
def SliceProductsStatement : Prop :=
  SliceFactorsStatement →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom], HeckeData.Covers X.U.K →
  ∀ {σ : Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
    {S₀ : Finset (FinitePlace F)} (P : AdmissibleFactors.{r,w} X S₀ O.U)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀)) (A : SliceFamily X σ S₀),
    (∀ i : RestrictedOccurrences (P := O.P) O.U, P.Realizes i.val.occ A (O.π i)) →
    ∀ j M trace, P.OnSlice N A j M trace →
      O.PacketProducts (A.S j) (A.test j)
        (fun p a => operatorTrace (P.op N (.inr p) a (A.v j p).val)) trace (A.W j)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
