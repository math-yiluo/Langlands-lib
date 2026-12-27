import Langlands.Endoscopy.Classification.WordDeterminant

/-! # Detecting the determinant twist on repeated packet labels -/

noncomputable section
namespace Langlands.Endoscopy
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a

namespace Packet.PairedPacket
variable {I C : Type*} [AddCommGroup C] (L : PairedPacket I C)

theorem packetVector_zero (π : I) : L.packetVector 0 π = (L.multiplicity π : ℂ) := by
  rw [packetVector, Finsupp.finsetSum_apply, multiplicity, Fintype.card_subtype,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : L.label j = π <;> simp [h]

theorem packetVector_of_constant (hc : L.ConstantOnFibers) (s : C) (j : L.Occ) :
    L.packetVector s (L.label j) = (L.multiplicity (L.label j) : ℂ) * L.pairing j s := by
  rw [← packetVector_zero, packetVector, packetVector, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : L.label k = L.label j
  · simp [h, hc k j h]
  · simp [h]

end Packet.PairedPacket

namespace ECR.Spectrum.DetTwist
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}
    {d : S.DetTwist P.group} {L : S.PacketAt P}

/-- The determinant preserves multiplicities, and any pair above matching
labels has the prescribed ratio of packet characters. -/
structure FiberTransport (d : S.DetTwist P.group) (L : S.PacketAt P) : Prop where
  count : ∀ π, L.multiplicity (d.twist π) = L.multiplicity π
  weight : ∀ j k, L.label k = d.twist (L.label j) → ∀ s : A P.I,
    L.pairing k (P.family.centralRelations.mkQ s) =
      parityCharacter (P.family.det s) * L.pairing j (P.family.centralRelations.mkQ s)

theorem FiberTransport.action (T : d.FiberTransport L) : Nonempty (d.PacketAction L) := by
  let e (π : S.Irr P.group) : {j // d.twist (L.label j) = π} ≃ L.Fiber π :=
    (Equiv.subtypeEquiv (Equiv.refl _) (fun j => show d.twist (L.label j) = π ↔
      L.label j = d.twist π from ⟨fun h => by rw [← h,d.involutive],
        fun h => by rw [h,d.involutive]⟩)).trans (Fintype.equivOfCardEq (T.count π))
  let σ := Equiv.ofFiberEquiv (f := fun j => d.twist (L.label j)) (g := L.label) e
  have hσ : ∀ j, L.label (σ j) = d.twist (L.label j) := Equiv.ofFiberEquiv_map e
  exact ⟨⟨σ,hσ,fun j => T.weight j _ (hσ j)⟩⟩

open private coefficient from Langlands.Endoscopy.Tempered.GeneratorAction

theorem fiberTransport_of_generators (d : S.DetTwist P.group)
    (indep : LinearIndependent ℂ (S.theta P.group)) (split : S.ComponentTests P.group)
    (hz : P.family.det (z _) = 0) (hc : L.ConstantOnFibers) (vanish : GeneratorVanish L) :
    d.FiberTransport L := by
  have count (π : S.Irr P.group) : L.multiplicity (d.twist π) = L.multiplicity π := by
    apply Nat.cast_injective (R := ℂ)
    simpa only [map_zero, AddChar.map_zero_eq_one, one_mul, PairedPacket.packetVector_zero] using
      coefficient d L indep split vanish 0 (.inl rfl) π
  refine ⟨count,?_⟩
  intro j k hk s
  let δ := parityCharacter.compAddMonoidHom (P.family.evenDet hz).toAddMonoidHom
  have weights : L.pairing k = δ * L.pairing j := by
    apply P.family.addChar_ext
    intro l
    have h := coefficient d L indep split vanish (e l) (.inr ⟨l,rfl⟩) (L.label j)
    rw [← hk, L.packetVector_of_constant hc _ k, L.packetVector_of_constant hc _ j,
      hk, count, mul_left_comm (parityCharacter _)] at h
    have pos : 0 < L.multiplicity (L.label j) := Fintype.card_pos_iff.mpr ⟨⟨j,rfl⟩⟩
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') h
  rw [weights]
  rfl

end ECR.Spectrum.DetTwist

namespace Classification.PacketTable
open Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}

open private sign_exists from Langlands.Endoscopy.Tempered.GeneratorAction

theorem evenAction_iff_generators_of_constant (hc : (B.packet x).ConstantOnFibers)
    (hp : 0 < x.G.degree) (reg : B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) :
    B.EvenAction x ↔ (B.C.kind (B.P x).group = .evenO → ECR.Spectrum.GeneratorVanish (B.packet x)) := by
  constructor
  · intro action he
    obtain ⟨_,_,_,_,⟨act⟩⟩ := action he
    exact act.generators
  · intro vanish he
    obtain ⟨χ,hχ⟩ := sign_exists he (fun h => (hp.ne' h).elim)
    obtain ⟨indep,split,twist⟩ := Tempered.residualSpectrum B x (reg he)
    obtain ⟨d,rep⟩ := twist χ hχ
    exact ⟨χ,d,hχ,rep,(d.fiberTransport_of_generators indep split
      (central_det_evenO hd he) hc (vanish he)).action⟩

/-- On the whole model the generator tests already read the packet weights. -/
theorem Transfers.Operators.WholeModel.evenAction (m : R.WholeModel x)
    (hp : 0 < x.G.degree) (reg : B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular)
    (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (test : B.C.kind (B.P x).group = .evenO → R.GeneratorTests (whole B x)) : B.EvenAction x := by
  apply (evenAction_iff_generators_of_constant m.constantOnFibers hp reg hd).mpr
  intro he s hs f hf
  rw [← m.value]
  have eq : wholeWord B x (s + (B.P x).sArthur) = (whole B x).residualLetter s := by
    have h : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    simp only [wholeWord, add_assoc, h, add_zero, residualLetter]
  rw [eq]
  refine test he _ ?_ f ?_
  · rcases hs with rfl | ⟨l,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨l,rfl⟩)
  · rwa [whole_component]

end Classification.PacketTable
end Langlands.Endoscopy
