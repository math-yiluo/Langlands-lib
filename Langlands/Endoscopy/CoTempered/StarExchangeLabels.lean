import Langlands.Endoscopy.CoTempered.StarSwap
import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.SwapPresentation

/-! # Reading the exchange on the tempered row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
universe u g r i o w t v k

/-- The character exchange and the labels on the original tempered row
determine the comparison of labels for the Jacquet calculation. -/
def StarExchangeLabelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    (R : StarCaseRealization X T) (L : TableLabels B W) (d : B.Swap p.residual)
    (σ : Equiv.Perm B.C.Block),
    B.Presents p.residual → B.Presents d.original → ExchangesAt B p.residual σ →
    SwapComponent σ d →
    LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block p.residual.G p.residual.field_eq b).val z).val) →
    TemperedBlockLabels L R.basis d.original T.field₀ →
    ∃ E : StarExchange R L d, E.swap = σ

end Langlands.Endoscopy.CoTempered
