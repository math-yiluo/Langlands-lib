import Langlands.Endoscopy.Classification.StableProducts

/-! # Supplementary support of the ordinary rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
universe u v w i g r o a b c d j h l t p

/-- A coefficient functional on the ordinary traces for any label tuple,
including those outside the prescribed packets. -/
theorem Provisional.AuxiliaryFamily.trace_selector {H : Type i} [AddCommGroup H]
    (U : AuxiliaryFamily.{h,l,t,p,i} H) (a : U.Tuple) :
    ∃ D : (U.Tests → ℂ) →ₗ[ℂ] ℂ, ∀ b, D (U.trace b) = if b = a then 1 else 0 := by
  let S : AuxiliaryFamily.{h,l,t,0,i} H := {
    V := U.V, Label := U.Label, Test := U.Test,
    packet := fun v => { Occ := Unit, label := fun _ => a v, pairing := fun _ => 1 },
    theta := U.theta, independent := U.independent, chosen := fun _ => (),
    unique := fun _ _ _ => Subsingleton.elim _ _, trivial := by intro y; simp }
  obtain ⟨D,hD,_⟩ := S.selector
  exact ⟨D,hD⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- A nonnegative finite combination cannot vanish on all tests of
component zero unless all its coefficients vanish. -/
theorem weights_zero_on_identity (d : B.S.DetTwist (B.P x).group)
    {J : Type j} [Fintype J] (π : J → B.S.Irr (B.P x).group) (m : J → ℕ)
    (zero : ∀ f, B.S.OnComponent 0 f →
      ∑ k, (m k : ℂ) * B.S.theta (B.P x).group (π k) f = 0) : ∀ k, m k = 0 := by
  let θ := B.S.theta (B.P x).group
  have hh : LinearIndependent ℂ θ := localIndependence.2 B x
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp hh)
  let L := (Finsupp.linearCombination ℂ (fun _ : B.S.Irr (B.P x).group => (1 : ℂ))).comp g
  have hL (c) : L (θ c) = 1 := by
    have hi := DFunLike.congr_fun hg (Finsupp.single c 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at hi
    simp only [L, LinearMap.comp_apply, hi, Finsupp.linearCombination_single, one_smul]
  have eq : ∑ k, (m k : ℂ) • (θ (π k) + θ (d.twist (π k))) = 0 := by
    funext f
    have ht (c) : θ c f + θ (d.twist c) f = 2 * θ c (B.partTest x 0 f) := by
      unfold θ
      rw [B.partTest_trace x c f, B.partTest_trace x (d.twist c) f,
        d.trace c 0 _ (B.partTest_support x 0 f), d.trace c 1 _ (B.partTest_support x 1 f),
        AddChar.map_zero_eq_one, show parityCharacter 1 = -1 by simp [parityCharacter]]
      ring
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply, ht,
      mul_left_comm (↑(m _) : ℂ) 2, ← Finset.mul_sum]
    rw [show ∑ k, (m k : ℂ) * θ (π k) (B.partTest x 0 f) = 0 from
      zero _ (B.partTest_support x 0 f), mul_zero]
  have h := congrArg L eq
  simp only [map_sum, map_smul, map_add, hL, smul_eq_mul, map_zero, ← Finset.sum_mul] at h
  have hn : ∑ k, m k = 0 := by
    exact_mod_cast (mul_eq_zero.mp h).resolve_right (by norm_num)
  exact fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hn k
    (Finset.mem_univ _)

namespace Transfers.DiscreteSamples.ProductData
variable {X : B.Transfers.{u,v,w,i,g,r,o,a}} {C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    {P : C.ProductData.{u,v,w,i,g,r,o,a,b,c,d,0,j,h,l,t,p} T}

/-- A row visible in the connected comparison has packet labels at
every supplementary place. -/
theorem Connected.supplementary (H : P.Connected) (d : B.S.DetTwist (B.P x).group)
    (k : P.J) (hk : P.rows.weight k ≠ 0) :
    ∃ π : T.Members, ∀ v, (T.aux v).packet.label (π v) = P.A k v := by
  by_contra hn
  let S := T.supplement P.free (fun v => Classical.choose (P.onto v 1))
  obtain ⟨L₀,hL⟩ := S.normalized.trace_selector (P.A k)
  let L : (T.Tests → ℂ) →ₗ[ℂ] ℂ := L₀
  let ℓ : (S.Tests → ℂ) →ₗ[ℂ] ℂ := L₀
  have ht (a : T.Labels) : L (T.rowTrace a) = if a = P.A k then 1 else 0 := by
    have h := hL a
    by_cases ha : a = P.A k
    · rw [ite_eq_left ha]
      exact h.trans (ite_eq_left ha)
    · rw [ite_eq_right ha]
      exact h.trans (ite_eq_right ha)
  have hv (y) : ℓ (S.value y) = 0 := by
    rw [S.expansion, map_sum]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hne : S.label π ≠ P.A k := fun he => hn ⟨π,congrFun he⟩
    rw [map_smul, show ℓ (S.trace (S.label π)) = 0 from (hL _).trans (ite_eq_right hne),
      smul_zero]
  have hc (t₀ : P.U.Tests) (y) : L (fun w => P.coefficient t₀ w y) = 0 := by
    let z := D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks)
    have hval := T.supplement_value P.free S.chosen (P.lift y)
    have he : (fun w => P.coefficient t₀ w y) = (P.signs.epsilon (z + y) *
        P.U.value (P.assembly.matchAt.localization.full (z + y)) t₀) • S.value (z + y) := by
      funext w
      have hw := hval w
      rw [P.section_eq] at hw
      exact congrArg (HMul.hMul (_ : ℂ)) hw.symm
    refine (congrArg L he).trans ?_
    exact (map_smul ℓ _ (S.value (z + y))).trans (by rw [hv, smul_zero])
  obtain ⟨N,hN⟩ := P.U.trace_selector (P.rows.aux k)
  let m := fun i => if P.A i = P.A k ∧ P.rows.aux i = P.rows.aux k then P.rows.weight i else 0
  suffices h : ∀ i, m i = 0 from hk (by simpa [m] using h k)
  apply weights_zero_on_identity d P.rows.localLabel m
  intro f hf
  let _ := Fintype.ofFinite (Late.components D.blocks x.G.kind)
  let V := fun i => (P.rows.weight i : ℂ) * B.S.theta (B.P x).group (P.rows.localLabel i) f
  have hz (t₀ : P.U.Tests) : ∑ i, (V i * P.U.trace (P.rows.aux i) t₀) *
      (if P.A i = P.A k then (1 : ℂ) else 0) = 0 := by
    have he : Late.Slice.scalar (s := D.blocks) (k := x.G.kind) •
        (∑ y : Late.components D.blocks x.G.kind,
          P.gl y.val f • (fun w => P.coefficient t₀ w y.val)) =
        componentFactor D.blocks x.G.kind •
          (∑ i, (V i * P.U.trace (P.rows.aux i) t₀) • T.rowTrace (P.A i)) := by
      funext w
      simpa only [Late.cosetValue, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        spectral, V] using H f (fun _ => hf) t₀ w
    have h := congrArg L he
    simp only [map_smul, map_sum, hc, mul_zero, Finset.sum_const_zero, ht, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by unfold componentFactor; split <;> norm_num)
  have ht₀ : ∑ i, (V i * (if P.A i = P.A k then (1 : ℂ) else 0)) •
      P.U.trace (P.rows.aux i) = 0 := by
    funext t₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_right_comm (V _) _ (P.U.trace _ t₀)] using hz t₀
  have h := congrArg N ht₀
  simp only [map_sum, map_smul, hN, map_zero, smul_eq_mul] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  by_cases ha : P.A i = P.A k <;> by_cases hb : P.rows.aux i = P.rows.aux k <;>
    simp [m, V, ha, hb]

/-- Recover the supplementary occurrences of a positive-weight row. -/
def Connected.members (H : P.Connected) (d : B.S.DetTwist (B.P x).group)
    (k : P.J) (hk : P.rows.weight k ≠ 0) : T.Members :=
  Classical.choose (H.supplementary d k hk)

theorem Connected.members_iff (H : P.Connected) (d : B.S.DetTwist (B.P x).group)
    (k : P.J) (hk : P.rows.weight k ≠ 0) (π : T.Members) :
    H.members d k hk = π ↔ ∀ v, (T.aux v).packet.label (π v) = P.A k v := by
  have h : ∀ v, (T.aux v).packet.label (H.members d k hk v) = P.A k v :=
    Classical.choose_spec (H.supplementary d k hk)
  exact ⟨fun he => he ▸ h, fun hp => funext fun v => P.free v ((h v).trans (hp v).symm)⟩

end Transfers.DiscreteSamples.ProductData
end Langlands.Endoscopy.Classification.PacketTable
