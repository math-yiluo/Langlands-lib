import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.ProvisionalPacket
import Langlands.Endoscopy.Packet.CharacterExtension
import Langlands.Endoscopy.Tempered.PacketReturnStatement

/-! # Isolated spectral counts and the tempered packet at the identity parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Tempered Tempered.InducedLabels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Provisional
variable {Z : B.Provisional x}

namespace Isolation
variable (E : Z.Isolation)

/-- Count copies across all characters, after removing the auxiliary factors. -/
def total (π : B.S.Irr (B.P x).group) : ℕ := ∑ χ, E.copies χ π

private def placeFiber (π : B.S.Irr (B.P x).group) :
    {j : E.Places // j.2.1.val = π} ≃ Σ χ, Fin (E.copies χ π) where
  toFun j := ⟨j.val.1, Fin.cast (congrArg (E.copies j.val.1) j.property) j.val.2.2⟩
  invFun j := ⟨⟨j.1,⟨π,by
    rw [Finsupp.mem_support_iff, ← E.scale]
    exact Nat.ne_of_gt (Nat.mul_pos (E.positive j.1) (Nat.zero_le _ |>.trans_lt j.2.isLt))⟩,j.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨χ,⟨τ,h⟩,n⟩,eq⟩
    change τ = π at eq
    subst τ
    rfl
  right_inv := by rintro ⟨χ,n⟩; rfl

/-- Occurrences over a fixed label, retaining the character and copy index. -/
theorem fiber (ha : E.Assigned) (π : B.S.Irr (B.P x).group) :
    Nonempty ((B.packet x).Fiber π ≃ Σ χ, Fin (E.copies χ π)) := by
  obtain ⟨e, labels, _⟩ := ha
  let f : E.packet.Fiber π ≃ (B.packet x).Fiber π := e.subtypeEquiv fun j => by
    change E.packet.label j = π ↔ (B.packet x).label (e j) = π
    rw [labels]
    rfl
  let h : E.packet.Fiber π ≃ {j : E.Places // j.2.1.val = π} :=
    E.enumeration.subtypeEquiv (fun _ => Iff.rfl)
  exact ⟨f.symm.trans (h.trans (E.placeFiber π))⟩

private theorem multiplicity_card {Irr H : Type*} [AddCommGroup H] (P : PairedPacket Irr H)
    (π : Irr) : P.multiplicity π = Nat.card (P.Fiber π) := by
  rw [PairedPacket.multiplicity, Nat.card_eq_fintype_card]

theorem multiplicity (ha : E.Assigned) (π : B.S.Irr (B.P x).group) :
    (B.packet x).multiplicity π = E.total π := by
  obtain ⟨e⟩ := E.fiber ha π
  rw [multiplicity_card, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [total, Fintype.card_fin]

theorem free_iff (ha : E.Assigned) :
    (B.packet x).MultiplicityFree ↔ ∀ π, E.total π ≤ 1 := by
  simp_rw [← E.multiplicity ha, PairedPacket.multiplicity, Fintype.card_le_one_iff_subsingleton]
  constructor
  · intro h π
    exact ⟨fun j k => Subtype.ext (h (j.property.trans k.property.symm))⟩
  · intro h j k eq
    exact congrArg Subtype.val ((h _).elim (⟨j,eq⟩ : (B.packet x).Fiber ((B.packet x).label k)) ⟨k,rfl⟩)

/-- The component criterion can be tested on the unscaled spectral support. -/
theorem component_iff (ha : E.Assigned) :
    B.ComponentTemperedMembers x ↔ ∀ χ π, E.counts χ π ≠ 0 → (B.group x).ComponentTempered π := by
  constructor
  · intro h χ π hπ
    obtain ⟨f⟩ := E.fiber ha π
    have pos : 0 < E.copies χ π := Nat.pos_of_ne_zero fun z => hπ (by rw [← E.scale, z, mul_zero])
    let j := f.symm ⟨χ,⟨0,pos⟩⟩
    rw [← j.property]
    exact h j.val
  · intro h j
    obtain ⟨f⟩ := E.fiber ha ((B.packet x).label j)
    obtain ⟨χ,n⟩ := f ⟨j,rfl⟩
    apply h χ
    rw [← E.scale]
    exact Nat.ne_of_gt (Nat.mul_pos (E.positive χ) ((Nat.zero_le _).trans_lt n.isLt))

theorem assigned_distribution (ha : E.Assigned) (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    B.S.distribution (B.P x) (B.packet x) s f = Z.normalized s f := by
  obtain ⟨e,labels,chars⟩ := ha
  rw [← E.distribution, ECR.Spectrum.distribution, ECR.Spectrum.distribution, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [labels]
  exact congrArg (· * B.S.theta (B.P x).group (E.packet.label j) f) (chars j _)

end Isolation

variable {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- The comparison identities use provisional values before identifying any
occurrences in the target packet. -/
structure Comparisons (Z : B.Provisional x) (D : B.Transfers.{u,v,w,i,g,r,o,a}) : Prop where
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = Z.normalized 0 h.val
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
    (D.E x s).value h = Z.normalized s f

theorem Comparisons.character (tests : Z.Comparisons D) (hp : B.Presents x)
    {E : Z.Isolation} (ha : E.Assigned) : B.Paired x ∧ D.ECR1 x ∧ D.ECR2 x := by
  refine ⟨⟨hp, fun j s => GoodFamily.addChar_sign ((B.packet x).pairing j) _⟩, ?_, ?_⟩
  · intro f h m
    exact (tests.principal f h m).trans (E.assigned_distribution ha 0 h.val).symm
  · intro s f hs h m
    exact (tests.ordered s f hs h m).trans (E.assigned_distribution ha s f).symm

end Provisional

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- With no positive-length presentation, every comparison of labels reduces
to the identity parabolic. The intertwining relation follows from ECR2. -/
theorem alir_of_whole (returnPacket : PacketReturnStatement.{u,v,w,i,g,r,o,a})
    (p : Presentations R (Presentation.whole B x)) (ecr : D.ECR2 x) : R.ALIR x := by
  obtain ⟨ℓ,⟨_,_,same,applies⟩,_⟩ := returnPacket R _ p
  obtain ⟨_,_,trace,alir⟩ := applies (same rfl)
  apply alir
  intro q z f hf h mh
  exact (ecr _ f hf h mh).trans (trace q z f)

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
