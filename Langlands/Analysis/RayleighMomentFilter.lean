import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LiminfLimsup

/-! # Selection of limiting Rayleigh moments -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Filter Topology

/-- The perturbed Rayleigh quotient in terms of the first three moments of a
symmetric operator at a unit vector, with perturbation along its image. -/
def rayleighMomentQuotient (a b c s : ℝ) : ℝ :=
  (a + 2 * s * b + s * s * c) / (1 + 2 * s * a + s * s * b)

/-- At a local maximum at zero the limiting variance vanishes. -/
theorem secondMoment_eq_sq_of_rayleighMomentQuotient_le {a b c : ℝ}
    (hm : ∀ s : ℝ, 0 < 1 + 2 * s * a + s * s * b → rayleighMomentQuotient a b c s ≤ a) :
    b = a ^ 2 := by
  let p (x y z s : ℝ) := x + 2 * s * y + s * s * z
  have hd (x y z : ℝ) : HasDerivAt (p x y z) (2 * y) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    simpa only [p, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add] using
      ((((h.const_mul 2).mul_const y).const_add x).fun_add ((h.fun_mul h).mul_const z))
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < p 1 a b s :=
    (hd 1 a b).continuousAt.eventually (lt_mem_nhds (by simp [p]))
  have hl : IsLocalMax (fun s => p a b c s - p 1 a b s * a) 0 := by
    filter_upwards [he] with s hs
    have h : p a b c s ≤ a * p 1 a b s := (div_le_iff₀ hs).mp (hm s hs)
    change p a b c s - p 1 a b s * a ≤ p a b c 0 - p 1 a b 0 * a
    rw [show p a b c 0 = a by simp [p], show p 1 a b 0 = 1 by simp [p]]
    linarith
  have h := hl.hasDerivAt_eq_zero ((hd a b c).sub ((hd 1 a b).mul_const a))
  linarith

variable {ι : Type*}

private theorem refine_limsup (F : Filter ι) [NeBot F] (u : ι → ℝ)
    (h : ∃ K, ∀ᶠ i in F, |u i| ≤ K) :
    ∃ G : Filter ι, G.NeBot ∧ G ≤ F ∧ Tendsto u G (𝓝 (limsup u F)) := by
  obtain ⟨K, hK⟩ := h
  have hc : MapClusterPt (limsup u F) F u := MapClusterPt.limsup
    (isCoboundedUnder_le_of_eventually_le F (hK.mono fun i hi => (abs_le.mp hi).1))
    (isBoundedUnder_of_eventually_le (hK.mono fun i hi => (abs_le.mp hi).2))
  rw [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] at hc
  exact ⟨_, hc, inf_le_right, tendsto_iff_comap.mpr inf_le_left⟩

/-- If all limiting Rayleigh perturbations are available as cluster values of the
first moment, refine the filter so that the first moment converges to its upper
limit and the second moment converges to its square. -/
theorem exists_rayleighMoment_refinement (F : Filter ι) [NeBot F] (A B C : ι → ℝ)
    (hA : ∃ K, ∀ᶠ i in F, |A i| ≤ K) (hB : ∃ K, ∀ᶠ i in F, |B i| ≤ K)
    (hC : ∃ K, ∀ᶠ i in F, |C i| ≤ K)
    (hpert : ∀ (G : Filter ι) [G.NeBot], G ≤ F → ∀ a b c : ℝ,
      Tendsto A G (𝓝 a) → Tendsto B G (𝓝 b) → Tendsto C G (𝓝 c) →
      ∀ s : ℝ, 0 < 1 + 2 * s * a + s * s * b → MapClusterPt (rayleighMomentQuotient a b c s) F A) :
    ∃ G : Filter ι, G.NeBot ∧ G ≤ F ∧ Tendsto A G (𝓝 (limsup A F)) ∧
      Tendsto B G (𝓝 (limsup A F ^ 2)) := by
  obtain ⟨F₁, h₁, hl₁, ha⟩ := refine_limsup F A hA
  obtain ⟨F₂, h₂, hl₂, hb⟩ := refine_limsup F₁ B (hB.imp fun _ h => h.filter_mono hl₁)
  obtain ⟨F₃, h₃, hl₃, hc⟩ := refine_limsup F₂ C (hC.imp fun _ h => h.filter_mono (hl₂.trans hl₁))
  have hp := hpert F₃ (hl₃.trans (hl₂.trans hl₁)) _ _ _
    (ha.mono_left (hl₃.trans hl₂)) (hb.mono_left hl₃) hc
  obtain ⟨K, hk⟩ := hA
  have he : limsup B F₁ = limsup A F ^ 2 := secondMoment_eq_sq_of_rayleighMomentQuotient_le
    (c := limsup C F₂) fun s hs => (hp s hs).le_limsup
      (isBoundedUnder_of_eventually_le (hk.mono fun i hi => (abs_le.mp hi).2))
  exact ⟨F₂, h₂, hl₂.trans hl₁, ha.mono_left hl₂, he ▸ hb⟩

end Langlands.Analysis
