import Langlands.Endoscopy.CoTempered.OrderedSwap
import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.Classification.GeneralStep

/-! # Connected fibers for the ordered packet comparison -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification OrderedSwap

universe t v k i g r o a

/-- The determinant action and the full pairing determine the connected
fibers. The same action supplies both inputs on the bounded table. -/
def OrderedFibersStatement : Prop :=
  (∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{t,v,k,i,g,max g r,o} K) (I : Reflections B) (x : Key K),
    B.Paired x → (B.packet x).MultiplicityFree → B.PairingBijection x → B.EvenAction x →
      ∀ h, Fibers.{t,v,k,i,g,r,o,i,i} I x h) ∧
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G → ∀ (K : Option (Quadratic V)),
    let B := (StarBounded.cut G.degree L).table K
    ∀ (x : Key K), x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table K).EvenAction x → B.EvenAction x ∧
        ∀ (I : Reflections B) h, Fibers.{t,v,k,i,g,r,o,i,i} I x h

end Langlands.Endoscopy.CoTempered
