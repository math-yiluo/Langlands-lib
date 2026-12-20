import Langlands.Endoscopy.Classification.LocalAubertSign

/-! # Distinguished-element equation for a family of local Aubert rows -/

namespace Langlands.Endoscopy.Classification
open Packet Parameter.DualPairs
universe u v w i g r o l

/-- The Jordan exponent counts the actual diagonal constituents, and reduction
of the Jordan data implies the distinguished-element equation on the family. -/
def LocalAubertSignStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n) (A : U.Bases),
    (∀ e : U.Entry, (e.data A).exponent = pairCount U.R.dual ((B.P e.key).blocks.bind U.R.classes)) ∧
    (U.Reductions A → U.Star)

end Langlands.Endoscopy.Classification
