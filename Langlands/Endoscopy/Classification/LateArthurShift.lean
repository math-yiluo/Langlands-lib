import Langlands.Endoscopy.Classification.LateGlobalization

/-! # The Arthur element in the restricted comparison -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet

universe u v w i g r o e

namespace Late
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c)

/-- The sign of the central element of the Arthur `SL₂` on every global block. -/
def arthurVector : A s.Index := arthurElement fun i => i.val.n

theorem arthurVector_det : s.family.det (arthurVector s) = 0 := by
  change (∑ i : s.Index, arthurVector s i * (i.val.degree : ZMod 2)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : Even (i.val.n : ℕ)
  · have hn := ZMod.natCast_eq_zero_iff_even.mpr h
    simp [Parameter.GlobalGL.Block.degree, hn]
  · simp [arthurVector, arthurElement, h]

/-- The same Arthur element in the component subgroup for this kind of group. -/
def arthur (k : ECR.Kind) : components s k :=
  ⟨s.family.centralRelations.mkQ (arthurVector s), by
    have h : s.family.centralRelations.mkQ (arthurVector s) ∈
        s.family.plus.map s.family.centralRelations.mkQ :=
      ⟨arthurVector s, arthurVector_det s, rfl⟩
    cases k <;> first | exact h | exact Submodule.mem_top⟩

end Late

/-- Localization at the distinguished and auxiliary places and the change
of variables in the unnormalized endoscopic sum. -/
def LateArthurShiftStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x),
    letI := Fintype.ofFinite (Late.components Γ.blocks x.G.kind)
    let s := Late.arthur Γ.blocks x.G.kind
    Γ.atPlace.localization.full s.val =
        (B.P x).family.centralRelations.mkQ (B.P x).sArthur ∧
    (∀ v, (Γ.aux v).localization.full s.val =
      ((Γ.aux v).table.P (Γ.aux v).key).family.centralRelations.mkQ
        ((Γ.aux v).table.P (Γ.aux v).key).sArthur) ∧
    (∀ (ε : AddChar (Late.components Γ.blocks x.G.kind) ℂ)
        (term : Late.components Γ.blocks x.G.kind → ℂ),
      ∑ t, ε (s + t) * term t = ∑ y, ε y * term (s + y))

end Langlands.Endoscopy.Classification
