import Langlands.Global.GeneralLinearResidualIntervalJointCancellation
import Langlands.Analysis.SeveralComplex.HolomorphicGenericHyperplaneDivision

/-! # Double zeros of symmetric holomorphic numerators -/
noncomputable section
open Set Filter Langlands.Analysis.SeveralComplex
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.Global.GeneralLinearResidual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Z" => (ι → ℂ)
local notation "P" => (ι × ι)

/-- An oriented collection of equality walls on which the numerator vanishes,
with invariance under the corresponding coordinate transpositions. -/
def HasSymmetricWallZeros (J : Finset P) (f : Z → ℂ) (U : Set Z) : Prop :=
  (∀ p ∈ J, p.swap ∉ J) ∧ ∀ p ∈ J, ∀ z ∈ U,
    (z p.1 = z p.2 → f z = 0) ∧ f (z ∘ Equiv.swap p.1 p.2) = f z

namespace HasSymmetricWallZeros
variable {J : Finset (ι × ι)} {f : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}

omit [Fintype ι] in
private theorem zero_after_division {i j : ι} (hne : i ≠ j) {z : ι → ℂ} (hz : z i = z j)
    (hU : IsOpen U) (hu : z ∈ U) {g : (ι → ℂ) → ℂ} (hg : ContinuousAt g z)
    (hs : ∀ w ∈ U, (w i - w j) * g w = ((w ∘ Equiv.swap i j) i - (w ∘ Equiv.swap i j) j) *
      g (w ∘ Equiv.swap i j)) : g z = 0 := by
  let u := fun t : ℂ => z + t • (Pi.single i (1 : ℂ) : Z)
  let v := fun t : ℂ => u t ∘ Equiv.swap i j
  have hu₀ : Tendsto u (𝓝[≠] 0) (𝓝 z) := by
    have hc : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
    exact (show Tendsto u (𝓝 0) (𝓝 z) by
      simpa [u] using hc.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds
  have hv₀ : Tendsto v (𝓝[≠] 0) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have h := (tendsto_pi_nhds.mp hu₀ (Equiv.swap i j k))
    rw [Equiv.apply_swap_eq_self hz] at h
    exact h
  suffices g z = -g z by linear_combination (norm := ring) this / 2
  refine tendsto_nhds_unique_of_eventuallyEq (hg.tendsto.comp hu₀) (hg.tendsto.comp hv₀).neg ?_
  filter_upwards [hu₀.eventually (hU.mem_nhds hu), self_mem_nhdsWithin] with t ht ht'
  change t ≠ 0 at ht'
  have h := hs (u t) ht
  have he : u t i - u t j = t := by simp [u, hne.symm, hz]
  change (u t i - u t j) * g (u t) = (v t i - v t j) * g (v t) at h
  have he' : v t i - v t j = -t := by
    simp only [v, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← neg_sub, he]
  rw [he, he', neg_mul, ← mul_neg] at h
  exact mul_left_cancel₀ ht' h

theorem exists_quotient (h : HasSymmetricWallZeros J f U) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ∃ g : Z → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U,
      coordinateDifferenceProduct J 0 z ^ 2 * g z = f z := by
  obtain ⟨hor, hs⟩ := h
  let ℓ (p : ι × ι) : (ι → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.1 -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) p.2
  have hne (p) (hp : p ∈ J) : p.1 ≠ p.2 := by
    intro heq
    exact hor p hp ((show p = p.swap from Prod.ext heq heq.symm) ▸ hp)
  have test (p) (hp : p ∈ J) : ℓ p (Pi.single p.1 1) = 1 := by
    simp [ℓ, (hne p hp).symm]
  have hnz (p) (hp : p ∈ J) : ℓ p ≠ 0 := by
    intro hzero
    simpa [hzero] using test p hp
  have ht (p) (hp : p ∈ J) (q) (hq : q ∈ J) (hpq : p ≠ q) :
      ∃ v, ℓ p v = 1 ∧ ℓ q v = 0 := by
    have hswap : p.swap ≠ q := fun e => hor p hp (e.symm ▸ hq)
    by_cases h₁ : q.1 = p.1 ∨ q.2 = p.1
    · have h₂ : q.1 ≠ p.2 ∧ q.2 ≠ p.2 := by
        rcases h₁ with h₁ | h₁
        · exact ⟨h₁.symm ▸ hne p hp, fun e => hpq (Prod.ext h₁.symm e.symm)⟩
        · exact ⟨fun e => hswap (Prod.ext e.symm h₁.symm), h₁.symm ▸ hne p hp⟩
      refine ⟨-Pi.single p.2 1, ?_, ?_⟩ <;> simp [ℓ, hne p hp, h₂.1, h₂.2]
    · push Not at h₁
      exact ⟨Pi.single p.1 1, test p hp, by simp [ℓ, h₁.1, h₁.2]⟩
  obtain ⟨d,hd,he⟩ := exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes
    J ℓ (fun _ => 0) hU hf hnz ht (fun p hp z hz heq => (hs p hp z hz).1 (sub_eq_zero.mp heq))
  simp only [sub_zero, smul_eq_mul] at he
  have hzero (p) (hp : p ∈ J) (z : Z) (hz : z ∈ U) (heq : ℓ p z = 0)
      (hrest : ∀ q ∈ J, q ≠ p → ℓ q z ≠ 0) : d z = 0 := by
    let g : Z → ℂ := fun w => (∏ q ∈ J.erase p, ℓ q w) * d w
    have hc : Continuous (fun w => ∏ q ∈ J.erase p, ℓ q w) := by fun_prop
    have hg : ContinuousAt g z := hc.continuousAt.mul
      (hd.continuousOn.continuousAt (hU.mem_nhds hz))
    have he' (w : Z) (hw : w ∈ U) : (w p.1 - w p.2) * g w = f w := by
      change ℓ p w * ((∏ q ∈ J.erase p, ℓ q w) * d w) = f w
      rw [← mul_assoc, Finset.mul_prod_erase _ (fun q => ℓ q w) hp, he w hw]
    let V := U ∩ (fun w : Z => w ∘ Equiv.swap p.1 p.2) ⁻¹' U
    have hV : IsOpen V := hU.inter (hU.preimage (continuous_pi fun _ => continuous_apply _))
    have hv : z ∈ V := ⟨hz, by
      change z ∘ Equiv.swap p.1 p.2 ∈ U
      rwa [show z ∘ Equiv.swap p.1 p.2 = z from funext (Equiv.apply_swap_eq_self (sub_eq_zero.mp heq))]⟩
    have hg0 := zero_after_division (hne p hp) (sub_eq_zero.mp heq) hV hv hg (fun w hw => by
      rw [he' w hw.1, he' _ hw.2, (hs p hp w hw.1).2])
    exact (mul_eq_zero.mp hg0).resolve_left (Finset.prod_ne_zero_iff.mpr fun q hq =>
      hrest q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)
  obtain ⟨g,hg,hg'⟩ := exists_holomorphic_quotient_of_generic_hyperplane_vanishing
    J ℓ (fun _ => 0) hU hd hnz ht hzero
  refine ⟨g,hg,fun z hz => ?_⟩
  simp only [sub_zero, smul_eq_mul] at hg'
  rw [sq, mul_assoc]
  simp only [coordinateDifferenceProduct, sub_zero]
  exact (congrArg ((∏ p ∈ J, ℓ p z) * ·) (hg' z hz)).trans (he z hz)

/-- The order of vanishing at an intersection is at least twice the
number of listed walls passing through it. -/
theorem local_bound (h : HasSymmetricWallZeros J f U) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {s : ι → ℂ} (hs : s ∈ U) (he : ∀ p ∈ J, s p.1 = s p.2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 s, ‖f z‖ ≤ M * ‖z - s‖ ^ (2 * J.card) := by
  obtain ⟨g,hg,hg'⟩ := h.exists_quotient hU hf
  refine ⟨(‖g s‖ + 1) * 2 ^ (2 * J.card), by positivity, ?_⟩
  have hlim := (hg.continuousOn.continuousAt (hU.mem_nhds hs)).norm.tendsto
  filter_upwards [hU.mem_nhds hs, hlim.eventually (gt_mem_nhds (show ‖g s‖ < ‖g s‖ + 1 by linarith))]
    with z hz hb
  have hp : ‖coordinateDifferenceProduct J 0 z‖ ≤ (2 * ‖z - s‖) ^ J.card := by
    rw [coordinateDifferenceProduct, Complex.norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hq => ?_
    rw [sub_zero, show z p.1 - z p.2 = (z - s) p.1 - (z - s) p.2 by
      simp only [Pi.sub_apply, he p hq, sub_sub_sub_cancel_right]]
    exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm (z - s) p.1, norm_le_pi_norm (z - s) p.2])
  rw [← hg' z hz, norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2) hb.le (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm J.card, mul_pow]
  ring

end HasSymmetricWallZeros
end Langlands.Global.GeneralLinearResidual
