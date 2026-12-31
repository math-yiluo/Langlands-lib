import Langlands.Endoscopy.Classification.DiscreteProducts
import Langlands.Endoscopy.Classification.TwistedPieces

/-! # Restricting a single global outer action to supplementary selections -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open PacketTable.Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o e

namespace LocalGroup.ConnectedMember
variable {L : LocalGroup.{g}} {π π' : L.Irr.{g,r}}

/-- Transport the full label without changing the constituent representation. -/
def relabel (M : L.ConnectedMember π) (h : π = π') : L.ConnectedMember π' where
  V := M.V
  rep := M.rep
  adm := M.adm
  irr := M.irr
  inc := h ▸ M.inc
  inj := by subst π'; exact M.inj

end LocalGroup.ConnectedMember

namespace PacketTable.SimpleLifts.Places
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places}
    {I U J : Type*} (A : J → T.Labels) (R : SpectralRows I U J)

/-- The global involution preserves all full labels, and conjugates
the connected constituent at one fixed supplementary place. -/
structure OuterRows (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection) where
  perm : Equiv.Perm J
  involutive : Function.Involutive perm
  weight : ∀ j, R.weight (perm j) = R.weight j
  localLabel : ∀ j, R.localLabel (perm j) = R.localLabel j
  aux : ∀ j, R.aux (perm j) = R.aux j
  supplementary : ∀ j, A (perm j) = A j
  member : ∀ j, ((T.aux v).table.group (T.aux v).key).ConnectedMember (A j v)
  transport : ∀ j, Nonempty ((member (perm j)).rep.Equiv
    ((member j).rep.comp F.c.toMulEquiv.toMonoidHom))

namespace OuterRows
variable {A R} {v : T.V} {F : ((T.aux v).table.group (T.aux v).key).Reflection}
    (Q : OuterRows A R v F)

/-- Restriction to a fibre does not require freeness on the unselected rows. -/
def reflected (free : ∀ v, (T.aux v).packet.MultiplicityFree) (π : T.Members)
    (hi : ((T.aux v).table.group (T.aux v).key).identity.toSubgroup.index = 2)
    (hs : ((T.aux v).table.group (T.aux v).key).SignInvariant ((T.aux v).packet.label (π v))) :
    ((T.supplement free π).retain A R).Reflected F ((T.aux v).packet.label (π v)) := by
  let S := T.supplement free π
  let f : S.Selected A → S.Selected A :=
    fun j => ⟨Q.perm j.val, (Q.supplementary j.val).trans j.property⟩
  have hf : Function.Involutive f := fun j => Subtype.ext (Q.involutive j.val)
  let M := fun j : S.Selected A => (Q.member j.val).relabel
    (show A j.val v = (T.aux v).packet.label (π v) from congrFun j.property v)
  exact {
    perm := ⟨f,f,hf,hf⟩
    involutive := hf
    weight := fun j => Q.weight j.val
    localLabel := fun j => Q.localLabel j.val
    aux := fun j => Q.aux j.val
    member := M
    pieces := fun j => (M j).pieces_of_sign F hi hs
    transport := fun j => Q.transport j.val }

end OuterRows

/-- An even-dimensional local factor is needed only for a parent of odd
Arthur length. This holds, for example, for two-dimensional factors. -/
def EvenFactors (T : D.Places) (v : T.V) : Prop :=
  ∀ j, Odd ((T.aux v).parent j).val.n.val →
    Even (((T.aux v).table.factorRank (T.aux v).key j : ℕ))

theorem EvenFactors.dimensions {v : T.V} (h : T.EvenFactors v) :
    ∀ j, Even ((T.aux v).localization.family.dim j) := by
  intro j
  change Even (((T.aux v).table.factorRank (T.aux v).key j : ℕ) *
    (T.aux v).table.C.arthurDim (((T.aux v).table.P (T.aux v).key).block j))
  rw [(T.aux v).arthur]
  rcases Nat.even_or_odd ((T.aux v).parent j).val.n.val with he | ho
  · exact he.mul_left _
  · exact (h j ho).mul_right _

/-- A single place and one involution suffice for every supplementary
selection, including an empty fibre. -/
theorem flip_of_outer (assembly : SimpleLifts.Assembly T)
    (free : ∀ v, (T.aux v).packet.MultiplicityFree)
    (hk : x.G.kind = .evenO) (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection)
    (Q : OuterRows A R v F) (hd : T.EvenFactors v)
    (ha : (T.aux v).table.EvenAction (T.aux v).key)
    (hinj : Function.Injective (T.aux v).packet.pairing) (π : T.Members) :
    ((T.aux v).table.group (T.aux v).key).identity.toSubgroup.index = 2 ∧
    Nonempty (((T.supplement free π).retain A R).Reflected F ((T.aux v).packet.label (π v))) := by
  have hp : 0 < x.G.degree := by
    rw [← assembly.degree]
    change 0 < ∑ b ∈ D.blocks.support, b.degree
    exact Finset.sum_pos (fun b _ => Nat.mul_pos b.m.property b.n.property) D.blocks.nonempty
  have hkind := (T.aux v).kind.trans hk
  have hi : ((T.aux v).table.group (T.aux v).key).identity.toSubgroup.index = 2 := by
    have h := (T.aux v).table.components ((T.aux v).table.P (T.aux v).key).group
      (by rw [(T.aux v).table.group_eq, (T.aux v).degree]; exact hp)
    rw [(T.aux v).table.kind, (T.aux v).table.group_eq, hkind] at h
    exact h
  exact ⟨hi, ⟨Q.reflected free π hi (ha.signInvariant hkind hd.dimensions hinj (π v))⟩⟩

end PacketTable.SimpleLifts.Places
end Langlands.Endoscopy.Classification
