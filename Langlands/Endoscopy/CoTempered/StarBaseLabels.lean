import Langlands.Endoscopy.CoTempered.StarFieldSwap
import Langlands.Endoscopy.Classification.SwapLabels

/-! # Reading the Jacquet weight bases from the field labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.AubertFamily
universe u g r i o t v k s w

/-- The Weil class labeling of the Aubert family gives the same bases
used by the Jacquet comparisons. A full naming also embeds the auxiliary
label type into the infinitesimal classes. -/
def StarBaseLabelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {n : ℕ}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B n} {P : StarPlace.{u,t} V}
    {M : StarFieldModels P B} {A : U.Bases} (H : WeilLabels A M),
    (∃ X : StarBases U, X.bases = A) ∧
    (Function.Surjective H.names → ∀ W : Type w, Nonempty (W ≃ P.Label) → Nonempty (W ↪ U.R.Class))

end Langlands.Endoscopy.CoTempered
