import Langlands.Endoscopy.Classification.ConnectedRestriction
import Langlands.Endoscopy.Classification.AubertClassical
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Connected inducing occurrences on a bounded row -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Generic PrincipalCuts
open scoped Classical
universe u v w i g r o b

namespace LocalGroup
variable {L : LocalGroup.{g}}

/-- When the distinguished subgroup is the entire group, use the original
model pulled back by the inclusion. -/
def wholeMember (h : ∀ z, z ∈ L.identity) (π : L.Irr.{g,r}) : L.ConnectedMember π where
  V := L.model π
  rep := (L.model π).representation.comp L.identity.toSubgroup.subtype
  adm := isAdmissible_comp_continuousMulEquiv (L.model π).representation (whole h).symm π.property
  irr := (isIrreducible_comp_continuousMulEquiv_iff (L.model π).representation (whole h).symm).mpr
    π.val.exists_eq.choose_spec.choose
  inc := Representation.IntertwiningMap.id _
  inj := Function.injective_id

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {H : Type b} [AddCommGroup H]

/-- A connected inducing family with a representative in every fibre. In the
orthogonal case each fibre consists of exactly one determinant orbit of labels.
The same orbit may occur in several fibres. -/
structure InducingRow (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (q : H →+ (B.P x).family.Full) where
  presents : PresentsConnected (B.P x) q
  I : Type o
  [finite : Fintype I]
  res : (B.packet x).Occ → I
  pick : I → (B.packet x).Occ
  section_pick : Function.RightInverse pick res
  fibre_inj : ∀ i, Function.Injective (fun j : {j // res j = i} => (B.packet x).label j.val)
  orbits : ((∀ z, z ∈ (B.group x).identity) ∧ Function.Injective res) ∨
    (B.C.kind (B.P x).group = .evenO ∧ ∃ d : B.S.DetTwist (B.P x).group,
      (∀ j, (B.packet x).label j = (B.packet x).label (pick (res j)) ∨
        (B.packet x).label j = d.twist ((B.packet x).label (pick (res j)))) ∧
      ∀ i, ∃ j, res j = i ∧ (B.packet x).label j = d.twist ((B.packet x).label (pick i)))
  compatible : ∀ j y, (B.packet x).pairing j (q y) = (B.packet x).pairing (pick (res j)) (q y)
  member : ∀ i, (B.group x).ConnectedMember ((B.packet x).label (pick i))
  embeds : ∀ i j, res j = i → ∃ e : (member i).rep.IntertwiningMap
    (((B.group x).model ((B.packet x).label j)).representation.comp
      (B.group x).identity.toSubgroup.subtype), Function.Injective e

attribute [instance] InducingRow.finite

namespace InducingRow
variable {q : H →+ (B.P x).family.Full}

def wholeRow (h : ∀ z, z ∈ (B.group x).identity) (hq : PresentsConnected (B.P x) q) :
    B.InducingRow x q where
  presents := hq
  I := (B.packet x).Occ
  res := id
  pick := id
  section_pick _ := rfl
  fibre_inj _ j k _ := Subtype.ext (j.property.trans k.property.symm)
  orbits := .inl ⟨h,Function.injective_id⟩
  compatible _ _ := rfl
  member j := LocalGroup.wholeMember h ((B.packet x).label j)
  embeds i j e := by
    change j = i at e
    subst j
    exact ⟨Representation.IntertwiningMap.id _, Function.injective_id⟩

def ofConnected (hne : B.C.kind (B.P x).group ≠ .evenO)
    (hz : B.C.kind (B.P x).group = .symplectic → (B.P x).family.det (z (B.P x).I) = 1) :
    B.InducingRow x (AddMonoidHom.id (B.P x).family.Full) :=
  wholeRow (B.Y.connected _ hne) ((connectedDistribution.{u,v,w,i,g,r,o,i,o,o} (B.P x)).1 hne hz)

def ofEven {d : B.S.DetTwist (B.P x).group} (he : B.C.kind (B.P x).group = .evenO)
    (F : OrbitFibres (B.packet x) d q) (M : Members F) (h : ReadsMembers F M) :
    B.InducingRow x q where
  presents := F.presents
  I := F.I
  res := F.res
  pick := F.rep
  section_pick := F.section_rep
  fibre_inj := F.injective
  orbits := .inr ⟨he,d,F.orbit,F.partner⟩
  compatible := F.pairing
  member := M
  embeds i j e := h.1 i ⟨j,e⟩

variable (R : B.InducingRow x q)

abbrev pairing (j : R.I) : AddChar H ℂ := ((B.packet x).pairing (R.pick j)).compAddMonoidHom q

def labels : ConnectedLabels.{u,v,w,i,g,max g (r+1),o,o,b} (B.packet x) R.I where
  B := H
  q := q
  presents := R.presents
  ρ := R.res
  η := R.pairing
  pairing := R.compatible

/-- The distinguished Arthur class on the connected quotient. -/
def arthur : H := (arthurLift R.presents).exists.choose

theorem arthur_eq : q R.arthur = (B.P x).family.centralRelations.mkQ (B.P x).sArthur :=
  (arthurLift R.presents).exists.choose_spec

theorem shifted (j : (B.packet x).Occ) (s : A (B.P x).I) (y : H)
    (hy : q y = (B.P x).family.centralRelations.mkQ s) :
    R.pairing (R.res j) (y + R.arthur) = B.sign x j (s + (B.P x).sArthur) := by
  change (B.packet x).pairing (R.pick (R.res j)) (q (y + R.arthur)) = _
  rw [← R.compatible,sign,map_add q,hy,R.arthur_eq,map_add (B.P x).family.centralRelations.mkQ]

theorem signs (h : B.Paired x) (j : R.I) (y : H) :
    R.pairing j y = 1 ∨ R.pairing j y = -1 := by
  obtain ⟨s,e⟩ := (B.P x).family.centralRelations.mkQ_surjective (q y)
  have hs := h.2 (R.pick j) s
  simp only [sign,e] at hs
  exact hs

end InducingRow
end PacketTable
end Langlands.Endoscopy.Classification
