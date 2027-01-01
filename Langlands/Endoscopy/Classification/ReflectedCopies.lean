import Langlands.Endoscopy.Classification.JointExtensions
import Langlands.Endoscopy.Classification.SupplementaryReflection

/-! # Lifting a reflection of connected copies to full rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o n m

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}

/-- A finite list of connected tuples, with a separate auxiliary label
and multiplicity for each index. Different indices may have identical data. -/
structure CopyFamily (A : Assembly T) (U : Type m) where
  I : Type n
  [finite : Fintype I]
  factors : I → A.ConnectedTuple
  aux : I → U
  weight : I → ℕ

attribute [instance] CopyFamily.finite

namespace CopyFamily
variable {U : Type m} {A : Assembly T} (H : CopyFamily A U) (R : JointExtensions T)

abbrev Index := Σ j, R.Row (H.factors j)

def rows : SpectralRows (B.S.Irr (B.P x).group) U (H.Index R) where
  localLabel k := k.2.1.val
  aux k := H.aux k.1
  weight k := H.weight k.1

def labels (k : H.Index R) : T.Labels := fun v => (k.2.2 v).val

theorem ext {k k' : H.Index R} (hi : k.1 = k'.1)
    (hm : (H.rows R).localLabel k = (H.rows R).localLabel k')
    (hs : H.labels R k = H.labels R k') : k = k' := by
  obtain ⟨j,π,y⟩ := k
  obtain ⟨j',π',y'⟩ := k'
  change j = j' at hi
  subst j'
  have hm' : π = π' := Subtype.ext hm
  have hs' : y = y' := funext fun v => Subtype.ext (congrFun hs v)
  rw [hm', hs']

/-- The equivalence classes fix both the copy index and all supplementary
full labels. The distinguished full label is free to vary. -/
def fibre : Setoid (H.Index R) := Setoid.ker (fun k => (k.1,H.labels R k))

theorem complete (k : H.Index R) (ρ : (B.group x).Irr.{g,r})
    (e : Representation.Equiv
      (((B.group x).model ρ).representation.comp (B.group x).identity.toSubgroup.subtype)
      (((B.group x).model ((H.rows R).localLabel k)).representation.comp
        (B.group x).identity.toSubgroup.subtype)) :
    ∃ k', (H.fibre R).r k k' ∧ (H.rows R).localLabel k' = ρ := by
  have h := R.main.mem.mp k.2.1.property
  exact ⟨⟨k.1,⟨ρ,R.main.mem.mpr (h.transport e)⟩,k.2.2⟩,rfl,rfl⟩

/-- A permutation of connected copies implementing conjugation at one
supplementary place. No freeness is required on the copy indices. -/
structure Flip (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection) where
  perm : Equiv.Perm H.I
  involutive : Function.Involutive perm
  weight : ∀ j, H.weight (perm j) = H.weight j
  aux : ∀ j, H.aux (perm j) = H.aux j
  main : ∀ j, H.factors (perm j) none = H.factors j none
  away : ∀ j w, w ≠ v → H.factors (perm j) (some w) = H.factors j (some w)
  conjugate : ∀ j, let L := (T.aux v).table.group (T.aux v).key
                   Nonempty (Representation.Equiv
                     (L.onIdentity.model (H.factors (perm j) (some v))).representation
                     ((L.onIdentity.model (H.factors j (some v))).representation.comp
                       F.c.toMulEquiv.toMonoidHom))

namespace Flip
variable {H} {v : T.V} {F : ((T.aux v).table.group (T.aux v).key).Reflection}
    (Q : H.Flip v F)

include Q in
theorem mem (k : H.Index R) (w : T.V) :
    (k.2.2 w).val ∈ (R.aux w).labels (H.factors (Q.perm k.1) (some w)) := by
  by_cases h : w = v
  · subst w
    exact (R.aux v).mem.mpr (((R.aux v).mem.mp (k.2.2 v).property).reflect F
      (Q.conjugate k.1).some)
  · rw [Q.away _ _ h]
    exact (k.2.2 w).property

include Q in
def act (k : H.Index R) : H.Index R :=
  ⟨Q.perm k.1, ⟨k.2.1.val, by rw [Q.main]; exact k.2.1.property⟩,
    fun w => ⟨(k.2.2 w).val, Q.mem R k w⟩⟩

theorem act_twice : Function.Involutive (Q.act R) := fun k =>
  H.ext R (Q.involutive k.1) rfl rfl

/-- The lift keeps every full label fixed. The chosen connected member
at the reflected place records its action within the restriction. -/
def outerRows : Places.OuterRows (H.labels R) (H.rows R) v F where
  perm := ⟨Q.act R,Q.act R,Q.act_twice R,Q.act_twice R⟩
  involutive := Q.act_twice R
  weight k := Q.weight k.1
  localLabel _ := rfl
  aux k := Q.aux k.1
  supplementary _ := rfl
  member k := ((R.aux v).mem.mp (k.2.2 v).property).member
  transport k := Q.conjugate k.1

end Flip
end CopyFamily
end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
