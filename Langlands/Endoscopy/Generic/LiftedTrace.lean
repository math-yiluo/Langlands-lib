import Langlands.Endoscopy.Generic.TableComparison

/-! # Connected traces read from unaveraged tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis Tempered ClassicalPacket

universe u v w i g r o j b h z e

/-- The trace on a test extended from the connected group reads the connected
character on the outer average, even if the lifted test is not invariant. -/
def LiftedTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S P}
    {w' : WhittakerDatum F X.G} (H : TableChart B X w'),
    (B.C.kind P.group ≠ .evenO → H.c = .refl _) →
    ∃ U : Coordinates X w', H.Realizes U ∧
      ∀ f, (X.labels w').Reads (U.lift f) (X.θ (outerAverage U.c f))

end Langlands.Endoscopy.Generic
