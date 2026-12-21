import Langlands.Endoscopy.CoTempered.FieldExchange
import Langlands.Endoscopy.CoTempered.SwapPresentation

/-! # Recognizing field exchange from an endoscopic row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u t v k i g r o

/-- Trace exchange at just one key recognizes the full swapped field
class. The component condition of the endoscopic row then works for
every permutation specified by the field representatives. -/
def FieldComponentStatement : Prop :=
  StarCatalogStatement.{t,v,k,i,g,r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    (M : StarFieldModels P B) (_A : PacketCoordinates B) (x : Key K),
    (∀ b c, M.Swapped b c ↔ ∀ w d a,
      Matrix.trace ((B.block x.G x.field_eq c).val ((w,d),a)).val =
        Matrix.trace ((B.block x.G x.field_eq b).val ((w,a),d)).val) ∧
    ∀ (s : Equiv.Perm B.C.Block), ExchangesAt B x s →
      (∀ b, M.Swapped b (s b)) ∧
      ∀ σ : Equiv.Perm B.C.Block, (∀ b, M.Swapped b (σ b)) →
        σ = s ∧ ∀ d : B.Swap x, SwapComponent s d → SwapComponent σ d

end Langlands.Endoscopy.CoTempered
