import Langlands.Endoscopy.CoTempered.InitialSupport
import Langlands.Endoscopy.CoTempered.FieldExchange

/-! # Transfer of parity along a common infinitesimal weight -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
universe u g r i o t v k

/-- A field catalog containing the swaps of its Arthur length-one entries
transfers parity between tempered blocks sharing an infinitesimal weight. -/
def InitialParityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B),
    (∀ b, B.C.arthurDim b = 1 → ∃ d, M.Swapped b d) → InitialSupport.Parity M

end Langlands.Endoscopy.CoTempered
