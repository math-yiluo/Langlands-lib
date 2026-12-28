import Langlands.Endoscopy.Classification.FiberGenerators

/-! # One complementary trace and the determinant action -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Spectrum.DetTwist
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
universe u v w i g r o
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    {d : S.DetTwist P.group} {L : S.PacketAt.{u,v,w,i,g,r,o} P}

/-- The connected pairing agrees whenever both labels occur. There is no
closure or multiplicity assumption on the packet. -/
def ConnectedAgreement (d : S.DetTwist P.group) (L : S.PacketAt P) : Prop :=
  ∀ j k, L.label k = d.twist (L.label j) → ∀ s : A P.I, P.family.det s = 0 →
    L.pairing k (P.family.centralRelations.mkQ s) = L.pairing j (P.family.centralRelations.mkQ s)

/-- An odd sign if any exist, otherwise any sign. -/
def Covers (P : Parameter C) (s : A P.I) : Prop :=
  ∀ x, P.family.det x = 0 ∨ P.family.det x = P.family.det s

theorem exists_cover (P : Parameter C) : ∃ s, Covers P s := by
  by_cases h : ∃ s, P.family.det s = 1
  · obtain ⟨s,hs⟩ := h
    have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact ⟨s,fun x => hs.symm ▸ bit (P.family.det x)⟩
  exact ⟨0,fun x => .inl (by
    have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (bit _).resolve_right (fun e => h ⟨x,e⟩))⟩

variable (d L)

theorem trace_coefficient (indep : LinearIndependent ℂ (S.theta P.group))
    (split : S.ComponentTests P.group) (s : A P.I)
    (vanish : ∀ f, S.OnComponent (P.family.det s + 1) f → S.distribution P L (s + P.sArthur) f = 0)
    (π : S.Irr P.group) :
    L.packetVector (P.family.centralRelations.mkQ s) (d.twist π) =
      parityCharacter (P.family.det s) * L.packetVector (P.family.centralRelations.mkQ s) π := by
  let v := L.packetVector (P.family.centralRelations.mkQ s)
  have eig : v.mapDomain d.twist = parityCharacter (P.family.det s) • v := by
    apply S.realize_injective indep
    funext f
    obtain ⟨f₁,f₂,h₁,h₂,sum⟩ := split.split (P.family.det s) f
    have hz : S.realize P.group v f₂ = 0 := by
      unfold v
      rw [PairedPacket.packetVector, ← S.weightedValue_eq L (fun π => Finsupp.single π 1),
        S.weightedValue_single, ← S.distribution_shift, vanish f₂ h₂, mul_zero]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, S.realize_add_test sum, S.realize_add_test sum,
      d.realize_twist _ h₁, d.realize_twist _ h₂, hz, mul_zero, add_zero, add_zero]
  have h := Finsupp.mapDomain_apply_of_injective d.twist.injective v (d.twist π)
  rw [d.involutive, eig, Finsupp.smul_apply, smul_eq_mul] at h
  exact h.symm

theorem norm_packetVector (hc : L.ConstantOnFibers) (s : A P.I) (π : S.Irr P.group) :
    ‖L.packetVector (P.family.centralRelations.mkQ s) π‖ = (L.multiplicity π : ℝ) := by
  by_cases h : ∃ j, L.label j = π
  · obtain ⟨j,rfl⟩ := h
    simp [L.packetVector_of_constant hc _ j]
  have hz : IsEmpty (L.Fiber π) := ⟨fun j => h ⟨j.val,j.property⟩⟩
  rw [PairedPacket.multiplicity,Fintype.card_eq_zero_iff.mpr hz,Nat.cast_zero,norm_eq_zero,
    PairedPacket.packetVector,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : L.label j ≠ π := fun e => h ⟨j,e⟩
  simp [hj]

variable {d L}

theorem transport_of_row (hc : L.ConstantOnFibers) (agree : d.ConnectedAgreement L)
    (indep : LinearIndependent ℂ (S.theta P.group)) (split : S.ComponentTests P.group)
    {s : A P.I} (cover : Covers P s)
    (vanish : ∀ f, S.OnComponent (P.family.det s + 1) f → S.distribution P L (s + P.sArthur) f = 0) :
    d.FiberTransport L := by
  have coeff := d.trace_coefficient L indep split s vanish
  have count (π : S.Irr P.group) : L.multiplicity (d.twist π) = L.multiplicity π := by
    have h := congrArg (fun z : ℂ => ‖z‖) (coeff π)
    have hu : ‖parityCharacter (P.family.det s)‖ = 1 := by
      by_cases e : P.family.det s = 0 <;> simp [parityCharacter,e]
    change ‖_‖ = ‖_ * _‖ at h
    rw [norm_mul,hu,one_mul,norm_packetVector L hc,norm_packetVector L hc] at h
    exact Nat.cast_injective (R := ℝ) h
  refine ⟨count,?_⟩
  intro j k hk x
  rcases cover x with hx | hx
  · rw [agree j k hk x hx,hx,AddChar.map_zero_eq_one,one_mul]
  have h := coeff (L.label j)
  rw [← hk,L.packetVector_of_constant hc _ k,L.packetVector_of_constant hc _ j,
    hk,count,mul_left_comm (parityCharacter _)] at h
  have pos : 0 < L.multiplicity (L.label j) := Fintype.card_pos_iff.mpr ⟨⟨j,rfl⟩⟩
  have ratio := mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') h
  have same := agree j k hk (x+s) (by rw [map_add,hx,CharTwo.add_self_eq_zero])
  rw [map_add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,ratio,← mul_assoc] at same
  have e := mul_right_cancel₀ (AddChar.val_isUnit _ _).ne_zero same
  have sq : parityCharacter (P.family.det s) * parityCharacter (P.family.det s) = 1 := by
    rw [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one]
  rw [hx,← e,mul_left_comm, sq,mul_one]

theorem PacketAction.row (a : d.PacketAction L) (s : A P.I) (f : S.Test P.group)
    (hf : S.OnComponent (P.family.det s + 1) f) : S.distribution P L (s + P.sArthur) f = 0 := by
  have h := a.vanish d.commutes_single s hf
  rw [S.weightedValue_single, ← S.distribution_shift] at h
  have ne : (↑(C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [Kind.index]
  exact (mul_eq_zero.mp h).resolve_left ne

theorem action_iff_row (hc : L.ConstantOnFibers) (indep : LinearIndependent ℂ (S.theta P.group))
    (split : S.ComponentTests P.group) {s : A P.I} (cover : Covers P s) :
    Nonempty (d.PacketAction L) ↔ d.ConnectedAgreement L ∧
      ∀ f, S.OnComponent (P.family.det s + 1) f → S.distribution P L (s + P.sArthur) f = 0 := by
  constructor
  · rintro ⟨a⟩
    refine ⟨?_,a.row s⟩
    intro j k hk x hx
    rw [hc _ _ (hk.trans (a.label j).symm),a.weight,hx,AddChar.map_zero_eq_one,one_mul]
  exact fun h => (transport_of_row hc h.1 indep split cover h.2).action

end Langlands.Endoscopy.ECR.Spectrum.DetTwist
