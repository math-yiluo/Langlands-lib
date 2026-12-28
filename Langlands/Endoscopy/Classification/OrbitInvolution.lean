import Langlands.Endoscopy.Classification.ConnectedFibres

/-! # A determinant involution from connected fibres and one sign -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.OrbitFibres
open Generic Packet ECR
open scoped Classical
set_option autoImplicit false
universe u v w i g r o b
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} {R : S.PacketAt.{u,v,w,i,g,r,o} P}
    {H : Type b} [AddCommGroup H] {q : H →+ P.family.Full}
    {d : S.DetTwist P.group} (F : OrbitFibres R d q)

/-- One twist partner in the same copy of the orbit. -/
def mate (j : R.Occ) : R.Occ := (F.closed (F.res j) ⟨j,rfl⟩).choose.val

theorem res_mate (j : R.Occ) : F.res (F.mate j) = F.res j :=
  (F.closed (F.res j) ⟨j,rfl⟩).choose.property

theorem label_mate (j : R.Occ) : R.label (F.mate j) = d.twist (R.label j) :=
  (F.closed (F.res j) ⟨j,rfl⟩).choose_spec

theorem unique_mate (j k : R.Occ) (hk : F.res k = F.res j)
    (hl : R.label k = d.twist (R.label j)) : k = F.mate j := by
  have h : (⟨k,hk⟩ : F.Fibre (F.res j)) = ⟨F.mate j,F.res_mate j⟩ :=
    F.injective _ (hl.trans (F.label_mate j).symm)
  exact congrArg Subtype.val h

theorem mate_involutive : Function.Involutive F.mate := by
  intro j
  symm
  exact F.unique_mate _ _ (F.res_mate j).symm (by rw [F.label_mate,d.involutive])

def swap : Equiv.Perm R.Occ := ⟨F.mate,F.mate,F.mate_involutive,F.mate_involutive⟩

include F in
theorem multiplicity (π : S.Irr P.group) : R.multiplicity (d.twist π) = R.multiplicity π := by
  symm
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv F.swap
  intro j
  change R.label j = π ↔ R.label (F.mate j) = d.twist π
  rw [F.label_mate, d.twist.injective.eq_iff]

theorem even_weight (j : R.Occ) (s : A P.I) (hs : P.family.det s = 0) :
    R.pairing (F.mate j) (P.family.centralRelations.mkQ s) =
      R.pairing j (P.family.centralRelations.mkQ s) := by
  obtain ⟨y,hy⟩ := (F.presents.2 _).mpr ⟨s,fun _ => hs,rfl⟩
  rw [← hy,F.pairing,F.res_mate,← F.pairing j]

/-- If an odd sign exists, choose just one. It must separate every occurrence
from its mate. This excludes singleton fibres in the odd case. -/
def Separates : Prop :=
  (∃ s, P.family.det s = 1) → ∃ s, P.family.det s = 1 ∧ ∀ j,
    R.pairing (F.mate j) (P.family.centralRelations.mkQ s) ≠
      R.pairing j (P.family.centralRelations.mkQ s)

private theorem square (j : R.Occ) (s : A P.I) :
    R.pairing j (P.family.centralRelations.mkQ s) * R.pairing j (P.family.centralRelations.mkQ s) = 1 := by
  have h : s + s = 0 := funext fun k => CharTwo.add_self_eq_zero (s k)
  rw [← AddChar.map_add_eq_mul,← map_add,h,map_zero,AddChar.map_zero_eq_one]

theorem weight (test : F.Separates) (j : R.Occ) (s : A P.I) :
    R.pairing (F.mate j) (P.family.centralRelations.mkQ s) =
      parityCharacter (P.family.det s) * R.pairing j (P.family.centralRelations.mkQ s) := by
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bit (P.family.det s) with h | h
  · rw [F.even_weight j s h,h,AddChar.map_zero_eq_one,one_mul]
  obtain ⟨t,ht,ne⟩ := test ⟨s,h⟩
  have opposite : R.pairing (F.mate j) (P.family.centralRelations.mkQ t) =
      - R.pairing j (P.family.centralRelations.mkQ t) :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two,square,square])).resolve_left (ne j)
  have even := F.even_weight j (s+t) (by rw [map_add,h,ht,CharTwo.add_self_eq_zero])
  rw [map_add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,opposite,mul_neg,← neg_mul] at even
  have hn : R.pairing j (P.family.centralRelations.mkQ t) ≠ 0 :=
    left_ne_zero_of_mul ((square (R := R) j t).trans_ne one_ne_zero)
  have sign : parityCharacter 1 = -1 := by simp [parityCharacter]
  rw [h,sign,neg_one_mul,← mul_right_cancel₀ hn even,neg_neg]

/-- The full action can be chosen involutive, even for repeated labels. -/
def action (test : F.Separates) : d.PacketAction R :=
  ⟨F.swap,F.label_mate,F.weight test⟩

theorem separates_of_action (hc : R.ConstantOnFibers) (a : d.PacketAction R) : F.Separates := by
  rintro ⟨s,hs⟩
  refine ⟨s,hs,fun j h => ?_⟩
  have sign : parityCharacter 1 = -1 := by simp [parityCharacter]
  rw [hc _ _ ((F.label_mate j).trans (a.label j).symm),a.weight,hs,sign,neg_one_mul] at h
  rcases mul_self_eq_one_iff.mp (square (R := R) j s) with e | e <;> rw [e] at h <;> norm_num at h

theorem action_iff (hq : PresentsConnected P q) (he : C.kind P.group = .evenO)
    (hc : R.ConstantOnFibers) : Nonempty (d.PacketAction R) ↔ ∃ F : OrbitFibres R d q, F.Separates := by
  constructor
  · rintro ⟨a⟩
    exact ⟨ofAction he hq a,(ofAction he hq a).separates_of_action hc a⟩
  · rintro ⟨T,hT⟩
    exact ⟨T.action hT⟩

end Langlands.Endoscopy.Classification.PacketTable.OrbitFibres
