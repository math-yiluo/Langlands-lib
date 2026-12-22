import Langlands.Endoscopy.Classification.ConnectedFibres
import Langlands.Endoscopy.Generic.TableRestriction
import Langlands.BaseChange.OpenSubgroupCliffordCharacter

/-! # Connected constituents of full orthogonal packet occurrences -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Generic Packet MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v w i g r o b

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- A model for one irreducible constituent of a restricted full label. -/
structure ConnectedMember (π : L.Irr.{g,r}) where
  V : Type r
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  rep : Representation ℂ L.identity.toSubgroup V
  adm : IsAdmissible rep
  irr : rep.IsIrreducible
  inc : rep.IntertwiningMap ((L.model π).representation.comp L.identity.toSubgroup.subtype)
  inj : Function.Injective inc

attribute [instance] ConnectedMember.add ConnectedMember.mod

/-- The character on the component with Haar measure restricted from the full group. -/
def ConnectedMember.trace {L : LocalGroup.{g}} {π : L.Irr.{g,r}} (M : L.ConnectedMember π) :
    Distribution L.identity.toSubgroup :=
  let H := L.identity.toSubgroup
  let μ := L.haar.comap ((↑) : H → L.X)
  letI : LocallyCompactSpace H := L.identity.isOpen.locallyCompactSpace
  haveI : μ.IsHaarMeasure := BaseChange.isHaarMeasure_comap_subtypeVal H L.identity.isOpen L.haar
  Character.distribution μ M.rep M.adm

/-- A chosen reflection and its action on the special orthogonal group. -/
structure Reflection where
  ε : L.X
  outside : ε ∉ L.identity
  square : ε * ε = 1
  c : L.identity.toSubgroup ≃ₜ* L.identity.toSubgroup
  commute : ∀ y : L.identity.toSubgroup, (y : L.X) * ε = ε * (c y : L.X)

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {H : Type b} [AddCommGroup H] {q : H →+ (B.P x).family.Full}
    {d : B.S.DetTwist (B.P x).group}

/-- Choose one connected constituent at each representative occurrence. -/
abbrev Members (F : OrbitFibres (B.packet x) d q) :=
  ∀ i, (B.group x).ConnectedMember ((B.packet x).label (F.rep i))

/-- Every chosen constituent occurs in every member of its fibre. It inherits
unitarity when available. The comparison uses the actual integrated traces. -/
def ReadsMembers (F : OrbitFibres (B.packet x) d q) (M : Members F) : Prop :=
  (∀ i, ∀ j : F.Fibre i, ∃ e : (M i).rep.IntertwiningMap
    (((B.group x).model ((B.packet x).label j.val)).representation.comp
      (B.group x).identity.toSubgroup.subtype), Function.Injective e) ∧
  (B.UnitaryMembers x → ∀ i, IsUnitarizable (M i).rep) ∧
  ∀ (D : (B.group x).Reflection) (f : SchwartzBruhat (B.group x).identity.toSubgroup),
    Tempered.outerAverage D.c f = f →
    let t := tableConnectedTest B x (ContinuousMulEquiv.refl _) f
    RestrictsAt (B.packet x) F.res t (fun i => (M i).trace f) ∧
      ∀ (s : A (B.P x).I) (y z : H), (B.P x).family.centralRelations.mkQ s = q y →
        q z = (B.P x).family.centralRelations.mkQ (B.P x).sArthur →
        B.S.distribution (B.P x) (B.packet x) s t.val =
          ∑ i, F.labels.η i (y + z) * (M i).trace f

end PacketTable

/-- Restriction at positive degree, for any presentation of the connected
component group. No multiplicity or temperedness hypothesis is imposed. -/
def ConnectedRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    B.C.kind (B.P x).group = .evenO → 0 < x.G.degree → (B.group x).haar.Regular →
    B.EvenAction x → ∀ {H : Type b} [AddCommGroup H] (q : H →+ (B.P x).family.Full),
      PresentsConnected (B.P x) q →
      ∃ (d : B.S.DetTwist (B.P x).group) (F : PacketTable.OrbitFibres (B.packet x) d q),
        Nonempty (PacketTable.Members F) ∧ ∀ M : PacketTable.Members F, PacketTable.ReadsMembers F M

end Langlands.Endoscopy.Classification
