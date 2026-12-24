import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.ECR.SupportedBranching
import Langlands.Endoscopy.Packet.DerivativeScalar
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

/-! # Detecting the determinant action at zero and the occurrence generators -/

noncomputable section
namespace Langlands.Endoscopy
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o

namespace ECR.Spectrum
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : Parameter.{u,v,w,i} C}

/-- Vanishing on the complementary component for the unshifted weights at
zero and at each occurrence generator. -/
def GeneratorVanish (L : S.PacketAt P) : Prop :=
  ∀ s : A P.I, (s = 0 ∨ ∃ j, s = e j) → ∀ f, S.OnComponent (P.family.det s + 1) f →
    S.distribution P L (s + P.sArthur) f = 0

namespace DetTwist
variable (d : S.DetTwist P.group) (L : S.PacketAt P)

private theorem coefficient (indep : LinearIndependent ℂ (S.theta P.group))
    (split : S.ComponentTests P.group) (vanish : GeneratorVanish L)
    (s : A P.I) (hs : s = 0 ∨ ∃ j, s = e j) (π : S.Irr P.group) :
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
        S.weightedValue_single, ← S.distribution_shift, vanish s hs f₂ h₂, mul_zero]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, S.realize_add_test sum, S.realize_add_test sum,
      d.realize_twist _ h₁, d.realize_twist _ h₂, hz, mul_zero, add_zero, add_zero]
  have h := Finsupp.mapDomain_apply_of_injective d.twist.injective v (d.twist π)
  rw [d.involutive, eig, Finsupp.smul_apply, smul_eq_mul] at h
  exact h.symm

/-- Multiplicity one turns the coefficient comparison at zero into a unique
permutation. The other coefficients give its entire pairing law. -/
theorem action_of_generators (indep : LinearIndependent ℂ (S.theta P.group))
    (split : S.ComponentTests P.group) (free : L.MultiplicityFree) (vanish : GeneratorVanish L) :
    Nonempty (d.PacketAction L) := by
  have moves (j : L.Occ) : ∃ k, L.label k = d.twist (L.label j) := by
    have h := d.coefficient L indep split vanish 0 (.inl rfl) (L.label j)
    rw [map_zero, map_zero, AddChar.map_zero_eq_one, L.packetVector_label free,
      AddChar.map_zero_eq_one, one_mul] at h
    by_contra! absent
    rw [PairedPacket.packetVector, Finsupp.finsetSum_apply, Finset.sum_eq_zero] at h
    · exact zero_ne_one h
    · intro k _
      simp [absent k]
  choose m label using moves
  have invol : Function.Involutive m := by
    intro j
    apply free
    rw [label, label, d.involutive]
  refine ⟨⟨⟨m,m,invol,invol⟩,label,?_⟩⟩
  intro j s
  change L.pairing (m j) _ = _
  have hs : s = ∑ k, s k • e k := by funext k; simp [Finset.sum_apply,e]
  rw [hs]
  refine Finset.sum_induction _ (fun x : A P.I => L.pairing (m j) (P.family.centralRelations.mkQ x) =
    parityCharacter (P.family.det x) * L.pairing j (P.family.centralRelations.mkQ x)) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add, AddChar.map_add_eq_mul, ha, hb, map_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    ring
  · simp only [map_zero, AddChar.map_zero_eq_one, one_mul]
  · intro k _
    have bit : ∀ n : ZMod 2, n = 0 ∨ n = 1 := by decide
    rcases bit (s k) with h | h
    · simp only [h, zero_smul, map_zero, AddChar.map_zero_eq_one, one_mul]
    · rw [h, one_smul, ← L.packetVector_label free, ← L.packetVector_label free, label]
      exact d.coefficient L indep split vanish (e k) (.inr ⟨k,rfl⟩) (L.label j)

theorem PacketAction.generators {t : S.DetTwist P.group} {Q : S.PacketAt P}
    (act : t.PacketAction Q) : GeneratorVanish Q := by
  intro s _ f hf
  have h := act.vanish t.commutes_single s hf
  rw [S.weightedValue_single, ← S.distribution_shift] at h
  have ne : (↑(C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [Kind.index]
  exact (mul_eq_zero.mp h).resolve_left ne

end DetTwist
end ECR.Spectrum

namespace Classification.PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private theorem sign_exists (he : B.C.kind (B.P x).group = .evenO)
    (triv : x.G.degree = 0 → ∀ z, z ∈ (B.group x).identity) :
    ∃ χ : (B.group x).X →* ℂˣ, ∀ z, (χ z : ℂ) = if z ∈ (B.group x).identity then 1 else -1 := by
  by_cases h : x.G.degree = 0
  · exact ⟨1,fun z => by simp [triv h z]⟩
  let H := (B.group x).identity.toSubgroup
  have pos : 0 < (B.index (B.P x).group).degree := by
    rw [B.group_eq]
    exact Nat.pos_of_ne_zero h
  have index : H.index = 2 := (B.components _ pos).trans (congrArg ECR.Kind.index he)
  let χ : (B.group x).X →* ℂˣ :=
    { toFun := fun z => if z ∈ H then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro a b
        have ab : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := Subgroup.mul_mem_iff_of_index_two index
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ab,ha,hb] }
  refine ⟨χ,fun z => ?_⟩
  change ((if z ∈ H then 1 else -1 : ℂˣ) : ℂ) = if z ∈ H then 1 else -1
  split <;> simp

/-- On a multiplicity-free packet it suffices to test the determinant law
on the generators. At degree zero the identity component is the whole group. -/
theorem evenAction_iff_generators (free : (B.packet x).MultiplicityFree)
    (reg : B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular)
    (triv : B.C.kind (B.P x).group = .evenO → x.G.degree = 0 → ∀ z, z ∈ (B.group x).identity) :
    B.EvenAction x ↔ (B.C.kind (B.P x).group = .evenO → ECR.Spectrum.GeneratorVanish (B.packet x)) := by
  constructor
  · intro action he
    obtain ⟨_,_,_,_,⟨act⟩⟩ := action he
    exact act.generators
  · intro vanish he
    obtain ⟨χ,hχ⟩ := sign_exists he (triv he)
    obtain ⟨indep,split,twist⟩ := Tempered.residualSpectrum B x (reg he)
    obtain ⟨d,rep⟩ := twist χ hχ
    exact ⟨χ,d,hχ,rep,d.action_of_generators _ indep split free (vanish he)⟩

end Classification.PacketTable
end Langlands.Endoscopy
