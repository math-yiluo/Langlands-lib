import Langlands.Endoscopy.CoTempered.SwapDeterminant
import Langlands.Endoscopy.CoTempered.TerminalDeterminantProof

/-! # Determinant partners after reindexing and the common correction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted Packet Tempered
open scoped Classical
universe u v w i g r o l j

namespace SwapDeterminant
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {M : B.Models} {R : InfinitesimalData.{u,v,w,l} B.C}

private theorem along {G H : B.C.G} (h : G = H) (t : B.S.DetTwist G) (π ρ : B.S.Irr G)
    (a : ρ = t.twist π) : (show B.S.Irr H from h ▸ ρ) =
      (show B.S.DetTwist H from h ▸ t).twist (show B.S.Irr H from h ▸ π) := by
  subst H
  exact a

private theorem old_label {X : B.Swap x} (T : Data.{u,v,w,i,g,r,o,j} M X) (b : X.old.Occ) :
    X.old.label (T.a.perm b) = (transported X T.t).twist (X.old.label b) :=
  along (B := B) (B.unique ((B.group_eq X.original).trans (B.group_eq x).symm))
    T.t _ _ (T.a.label b)

private theorem label (X : B.AubertRow R x) (T : Data.{u,v,w,i,g,r,o,j} M X.swap)
    (hr : (B.group x).haar.Regular) (b : X.swap.old.Occ) :
    (X.packet (B.duality M)).label (T.a.perm b) =
      (transported X.swap T.t).twist ((X.packet (B.duality M)).label b) := by
  have hp := T.pair b
  rw [old_label T b] at hp
  change (M (B.P x).group).dual (X.swap.old.label (T.a.perm b)) = _
  rw [old_label T b]
  exact terminalDeterminant B x hr T.D (M _) (transported X.swap T.t) _ hp

private theorem weight (X : B.AubertRow R x) (T : Data.{u,v,w,i,g,r,o,j} M X.swap)
    (Y : X.swap.Blocks) (b : X.swap.old.Occ) (s : A (B.P x).I) :
    (X.packet (B.duality M)).pairing (T.a.perm b) ((B.P x).family.centralRelations.mkQ s) =
      parityCharacter ((B.P x).family.det s) *
        (X.packet (B.duality M)).pairing b ((B.P x).family.centralRelations.mkQ s) := by
  let χ := (B.P x).family.overlapCharacter R.dual (fun j => (X.weights j).classes) X.iso
  let q := (B.P x).family.centralRelations.mkQ s
  change χ q * X.swap.old.pairing (T.a.perm b) q =
    parityCharacter _ * (χ q * X.swap.old.pairing b q)
  unfold q
  erw [Y.pairing_mkQ (T.a.perm b), Y.pairing_mkQ b, T.a.weight b, Y.det, mul_left_comm]

private theorem action (X : B.AubertRow R x) (T : Data.{u,v,w,i,g,r,o,j} M X.swap)
    (ha : X.Assigned (B.duality M)) (Y : X.swap.Blocks) (hr : (B.group x).haar.Regular) :
    Nonempty (B.Action x (transported X.swap T.t)) := by
  obtain ⟨e, hl, hw⟩ := ha
  simp only [Equiv.refl_apply, AddEquiv.refl_apply] at hl hw
  let σ : Equiv.Perm (X.packet (B.duality M)).Occ := T.a.perm
  refine ⟨⟨e.symm.trans (σ.trans e), ?_, ?_⟩⟩
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hl]
    exact label X T hr a
  · intro b s
    obtain ⟨a, rfl⟩ := e.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hw]
    exact weight X T Y a s

end SwapDeterminant
open SwapDeterminant

/-- Transport the original action and realize the required component representative. -/
theorem swapDeterminant : SwapDeterminantStatement.{u,v,w,i,g,r,o,l,j} := by
  intro W _ _ K B x R X M ha hY ho hr T
  obtain ⟨Y⟩ := hY
  have act := action X T ha Y hr
  obtain ⟨hi, ht, _⟩ := residualSpectrum B x hr
  refine ⟨act, fun s => Or.inr ⟨ho, hi, ht, ⟨_, act⟩, T.D.character, T.D.ε, ?_,
    T.D.not_mem, (pow_two _).trans T.D.mul_self, rfl⟩⟩
  intro z
  split
  · next hz => rw [T.D.character_of_mem hz, Units.val_one]
  · next hz => rw [T.D.character_of_not_mem hz, Units.val_neg, Units.val_one]

end Langlands.Endoscopy.CoTempered
