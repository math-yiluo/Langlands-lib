import Langlands.Endoscopy.Classification.OutsidePlaces
import Langlands.Endoscopy.Classification.LatePositive
import Langlands.Endoscopy.Classification.FixedPacketComparison

/-! # Base places for successive adelic splittings -/

noncomputable section
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global PacketTable PacketTable.SimpleLifts
universe u v w i g r o h

namespace PacketTable.SimpleLifts.Base
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (H : Base T)

/-- Base prime for a distinguished or auxiliary component. -/
def joint : Option T.V → FinitePlace H.F
  | none => H.u₀
  | some a => H.v a

/-- Select the components that carry the variable packet tests. -/
def selected (hi : Function.Injective H.joint) : Option T.V ↪ Place H.F :=
  ⟨fun a => .inr (H.joint a), Sum.inr_injective.comp hi⟩

/-- Select the additional finite components of the complementary tensor. -/
def additional (S : Finset (FinitePlace H.F)) : S ↪ Place H.F :=
  ⟨fun p => .inr p.val, Sum.inr_injective.comp Subtype.val_injective⟩

end PacketTable.SimpleLifts.Base

/-- The same fixed field and first splitting work for all auxiliary sign
choices. Additional places obey exactly the disjointness required to split
the remaining subgroup. -/
def OutsideBaseStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (P : FiniteData T),
    (∀ z, D.c z = z ↔ z ∈ Set.range (algebraMap P.base.F D.E)) ∧
    (∀ (R : T.Rows.{u,v,w,i,g,r,o,0,h}) (A : Assembly (T.withSigns R)) (a : Option T.V),
      (show FinitePlace D.E from A.globalization.jointPlace a).asIdeal.LiesOver
        (P.base.joint a).asIdeal) ∧
    ∃ hi : Function.Injective P.base.joint, ∀ S : Finset (FinitePlace P.base.F),
      Disjoint (Set.range (P.base.additional S)) (Set.range (P.base.selected hi)) ↔
        ∀ v ∈ S, v ≠ P.base.u₀ ∧ v ∉ Set.range P.base.v

end Langlands.Endoscopy.Classification
