import Langlands.Endoscopy.Tempered.RaySectionStatement

/-! # Propagation of the incident orbit under square dilation -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter

theorem raySection : RaySectionStatement := by
  intro F _ _ _ G _ _ _ Y _ _ _ _ _ _ _ B _ I X s x χ η b hfix hχ hstep hval ht hcover
    hx hcont hright hloc
  obtain ⟨t, htfix⟩ := hfix
  have hη : Tendsto (fun n => η (b n)) atTop (𝓝 x) := by
    simpa only [Function.comp_def,hx] using hcont.tendsto.comp ht
  refine ⟨hη, ?_⟩
  have hmove : Tendsto (fun n => (s ^ 2) • (t • η (b n))) atTop (𝓝 x) := by
    rw [← htfix]
    exact (hη.const_smul t).const_smul (s ^ 2)
  have hnext : ∀ᶠ n in atTop, ∃ k : G, k • η (χ ((s ^ 2) • (t • η (b n)))) =
      (s ^ 2) • (t • η (b n)) := hmove.eventually hloc
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ht.eventually hright).and (hcover.and hnext))
  obtain ⟨j,g,hg⟩ := (hN N le_rfl).2.1 _ (hN N le_rfl).1
  refine ⟨j,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨g,hg⟩
  | succ n hn ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨k,hk⟩ := (hN n hn).2.2
    have hb : χ ((s ^ 2) • (t • η (b n))) = b (n + 1) := by
      rw [← hval (n + 1) j, pow_succ' (s ^ 2) n, mul_smul]
      apply hstep
      rw [hχ, (hN n hn).1, hval]
    rw [hb, ← hd, smul_comm t ((s ^ 2) ^ n), ← mul_smul, ← pow_succ'] at hk
    refine ⟨(k⁻¹ * (t * d⁻¹))⁻¹, ?_⟩
    rw [inv_inv, mul_smul, mul_smul, ← smul_comm k⁻¹, ← hk, inv_smul_smul]

end Langlands.Endoscopy.Tempered
