import Langlands.Endoscopy.Classification.SupplementaryRestriction
import Langlands.Endoscopy.Classification.SupplementaryFamily
import Langlands.Endoscopy.Classification.LatePositive
import Langlands.Endoscopy.Classification.LocalAubertOverlap
import Langlands.Endoscopy.Classification.LateArthurShift
import Langlands.Endoscopy.ECR.CoTempered

/-! # Prescribing a supplementary tuple from local packet pairings -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet PacketTable.Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o e l

namespace AuxiliaryPlace.DualRow
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    {P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N} (R : P.DualRow.{u,v,w,i,g,r,o,e,l})

theorem packet_free (hf : (P.table.packet R.row.swap.original).MultiplicityFree) :
    P.packet.MultiplicityFree := by
  obtain ⟨e,he,_⟩ := R.assigned
  intro a b h
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  exact congrArg e (R.row.packet_free R.U.J hf ((he a).symm.trans (h.trans (he b))))

end AuxiliaryPlace.DualRow

namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- Undo the local component index when passing to the ordinary sum over
all members of a supplementary packet. -/
def packetFactor (a : A s.Index) (t : P.table.S.Test (P.table.P P.key).group) : ℂ :=
  (↑(P.table.C.kind (P.table.P P.key).group).index : ℂ) *
    P.table.S.distribution (P.table.P P.key) P.packet (P.localization.replicate a) t

theorem packetFactor_eq (a : A s.Index) (t : P.table.S.Test (P.table.P P.key).group) :
    P.packetFactor a t =
      ∑ j, P.packet.pairing j (P.localization.full (s.family.centralRelations.mkQ
        (Late.arthurVector s) + s.family.centralRelations.mkQ a)) *
        P.table.S.theta (P.table.P P.key).group (P.packet.label j) t := by
  have hi (k : ECR.Kind) : (k.index : ℂ) ≠ 0 := by cases k <;> norm_num [ECR.Kind.index]
  have he : P.localization.replicate (Late.arthurVector s) = (P.table.P P.key).sArthur := by
    rw [ECR.Parameter.sArthur_eq]
    funext j
    change Late.arthurVector s (P.parent j) = _
    simp only [Late.arthurVector, arthurElement, P.arthur]
  rw [packetFactor, ECR.Spectrum.distribution, ← mul_assoc, mul_inv_cancel₀ (hi _), one_mul,
    map_add P.localization.full, Localization.full_mk, Localization.full_mk, he,
    ← map_add, add_comm (P.table.P P.key).sArthur]
  rfl

end AuxiliaryPlace

namespace PacketTable.SimpleLifts.Places
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

abbrev Members := ∀ v, (T.aux v).packet.Occ

/-- Pull the actual packet back along the full localization. -/
def pullback (v : T.V) : PairedPacket.{_,_,o}
    ((T.aux v).table.S.Irr ((T.aux v).table.P (T.aux v).key).group) D.blocks.family.Full where
  Occ := (T.aux v).packet.Occ
  label := (T.aux v).packet.label
  pairing j := ((T.aux v).packet.pairing j).compAddMonoidHom
    (T.aux v).localization.full.toAddMonoidHom

/-- Ordinary packet traces on the full test spaces at the supplementary places. -/
def supplement (free : ∀ v, (T.aux v).packet.MultiplicityFree) (π : T.Members) :
    SupplementaryFamily D.blocks.family.Full where
  V := T.V
  Label v := (T.aux v).table.S.Irr ((T.aux v).table.P (T.aux v).key).group
  Test v := (T.aux v).table.S.Test ((T.aux v).table.P (T.aux v).key).group
  packet := T.pullback
  theta v := (T.aux v).table.S.theta ((T.aux v).table.P (T.aux v).key).group
  independent v := localIndependence.2 (T.aux v).table (T.aux v).key
  scalar _ _ := 1
  chosen := π
  unique v _ h := free v h
  positive _ := rfl

/-- The supplementary packet product before any tuple is selected. -/
theorem supplement_value (free : ∀ v, (T.aux v).packet.MultiplicityFree) (π : T.Members)
    (a : A D.blocks.Index) (t : (T.supplement free π).Tests) :
    (T.supplement free π).value (D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks) +
      D.blocks.family.centralRelations.mkQ a) t = ∏ v, (T.aux v).packetFactor a (t v) := by
  apply Finset.prod_congr rfl
  intro v _
  refine Eq.trans ?_ ((T.aux v).packetFactor_eq a (t v)).symm
  apply Finset.sum_congr rfl
  intro j _
  unfold SupplementaryFamily.coefficient
  rw [show (T.supplement free π).scalar v j = 1 from rfl, one_mul]
  rfl

/-- The choice depends on the desired character. The local packets and
trace functions remain fixed. -/
theorem prescribe (free : ∀ v, (T.aux v).packet.MultiplicityFree)
    (onto : ∀ v, Function.Surjective (T.aux v).packet.pairing)
    (χ : AddChar D.blocks.family.Full ℂ) :
    ∃ π : T.Members, (T.supplement free π).character = χ := by
  obtain ⟨φ,hφ⟩ := T.split_character χ
  choose π hπ using fun v => onto v (φ v)
  refine ⟨π, Eq.trans ?_ hφ⟩
  unfold SupplementaryFamily.character
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (fun η => AddChar.compAddMonoidHom η
    (T.aux v).localization.full.toAddMonoidHom) (hπ v)

/-- Obtain the prescription on positive members from the full dual rows
and multiplicity freedom of their tempered sources. -/
theorem prescribe_dual (R : T.Rows.{u,v,w,i,g,r,o,e,l})
    (full : ∀ v, (R v).Full)
    (hf : ∀ v, ((T.aux v).table.packet (R v).row.swap.original).MultiplicityFree)
    (χ : AddChar D.blocks.family.Full ℂ) :
    ∃ π : T.Members, (∀ v, π v ∈ (R v).positive) ∧
      (T.supplement (fun v => (R v).packet_free (hf v)) π).character = χ := by
  obtain ⟨π,hπ⟩ := T.prescribe (fun v => (R v).packet_free (hf v))
    (fun v => (full v).2.1.2) χ
  exact ⟨π,fun v => (full v).1.symm ▸ Set.mem_univ _,hπ⟩

end PacketTable.SimpleLifts.Places
end Langlands.Endoscopy.Classification
