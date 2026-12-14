import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Basic

/-! # Continuous families of measures on level sets -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace Langlands.Global.WeilSiegel

variable {X Y T : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [TopologicalSpace T]

/-- Fiber measures give continuous densities of weighted image measures.
The last identity is tested against arbitrary continuous functions because
the test on the source has compact support. -/
def HasContinuousFiberDensity [MeasurableSpace Y] (q : X → Y) (μ : Measure X) (ρ : Measure Y)
    (ν : Y → Measure X) : Prop :=
  (∀ y, ∀ᵐ x ∂ν y, q x = y) ∧
  ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
    Continuous (fun y => ∫ x, f x ∂ν y) ∧
    ∀ k : Y → ℂ, Continuous k → (∫ x, f x * k (q x) ∂μ) =
      ∫ y, (∫ x, f x ∂ν y) * k y ∂ρ

variable [T2Space X] [LocallyCompactSpace X]

omit [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] in
theorem compact_support_section {f : T × X → ℂ} (hs : HasCompactSupport f) (t : T) :
    HasCompactSupport (fun x => f (t,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_snd)
  exact fun x hx => ⟨(t,x), subset_tsupport f hx, rfl⟩

variable (ν : Y → Measure X) [∀ y, IsFiniteMeasureOnCompacts (ν y)]

/-- Continuity against fixed compact tests suffices when the compactly
supported test itself varies continuously in another parameter. -/
theorem continuous_fiber_integral
    (hν : ∀ f : X → ℂ, Continuous f → HasCompactSupport f → Continuous (fun y => ∫ x, f x ∂ν y))
    (f : T × X → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun p : T × Y => ∫ x, f (p.1,x) ∂ν p.2) := by
  have hfc (t : T) : Continuous (fun x => f (t,x)) := hc.comp (continuous_const.prodMk continuous_id')
  have hi (t : T) (y) := (hfc t).integrable_of_hasCompactSupport (μ := ν y) (compact_support_section hs t)
  let K := Prod.snd '' tsupport f
  have hk : IsCompact K := hs.isCompact.image continuous_snd
  obtain ⟨g, hg, -, hgs, hg'⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty _)
  have hcont : Continuous fun y => ∫ x, g x ∂ν y := by
    have h := hν (fun x => (g x : ℂ)) (Complex.continuous_ofReal.comp g.continuous)
      (hgs.comp_left Complex.ofReal_zero)
    simp_rw [integral_complex_ofReal] at h
    exact Complex.continuous_re.comp h
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, y⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := (∫ x, g x ∂ν y) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg (fun x => (hg' x).1)) zero_lt_one
  let δ := ε / 2 / M
  have hd : 0 < δ := div_pos (half_pos hε) hM
  have hsmall : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ‖f (s,x) - f (t,x)‖ < δ := by
    refine hk.eventually_forall_of_forall_eventually (P := fun s x => ‖f (s,x) - f (t,x)‖ < δ) ?_
    intro x _
    have h := (hc.sub ((hfc t).comp continuous_snd)).norm.continuousAt (x := (t,x))
    exact h.eventually (gt_mem_nhds (by simpa using hd))
  have hlim := (hν _ (hfc t) (compact_support_section hs t)).continuousAt (x := y)
  have hbound : ∀ᶠ b in 𝓝 y, (∫ x, g x ∂ν b) < M :=
    hcont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hsmall.prod_nhds (hbound.and (Metric.tendsto_nhds.mp hlim _ (half_pos hε)))]
    with p hp
  rcases hp with ⟨h1,h2,h3⟩
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, f (t,x) ∂ν p.2) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ h3) (add_halves ε)
  rw [dist_eq_norm, ← integral_sub (hi p.1 p.2) (hi t p.2)]
  have hgint := g.continuous.integrable_of_hasCompactSupport (μ := ν p.2) hgs
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hgint.const_mul δ) ?_) ?_
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K
    · simpa only [show g x = 1 from hg hx, mul_one] using (h1 x hx).le
    · have hzero (s : T) : f (s,x) = 0 := by
        by_contra h
        exact hx ⟨(s,x), subset_tsupport f h, rfl⟩
      simpa only [hzero, sub_self, norm_zero] using mul_nonneg hd.le (hg' x).1
  · rw [integral_const_mul]
    exact (mul_lt_mul_of_pos_left h2 hd).trans_eq (div_mul_cancel₀ _ hM.ne')

omit [BorelSpace X] [T2Space X] [LocallyCompactSpace X] [∀ y, IsFiniteMeasureOnCompacts (ν y)] in
theorem compact_support_fiber_integral [T2Space T] [T2Space Y]
    (q : X → Y) (hq : Continuous q) (hν : ∀ y, ∀ᵐ x ∂ν y, q x = y)
    {f : T × X → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun p : T × Y => ∫ x, f (p.1,x) ∂ν p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.isCompact.image (continuous_id'.prodMap hq))
  intro p hp
  by_contra h
  apply hp
  apply integral_eq_zero_of_ae
  filter_upwards [hν p.2] with x hx
  by_contra hz
  exact h ⟨(p.1,x), subset_tsupport _ hz, Prod.ext rfl hx⟩

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]

/-- Disintegrate the second variable while retaining the first variable as
an additional coordinate of the level. -/
theorem HasContinuousFiberDensity.integral_prod
    {q : X → Y} {μ : Measure X} {ρ : Measure Y} (hd : HasContinuousFiberDensity q μ ρ ν)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ] [SFinite μ] [SFinite ρ]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (η : Measure T) [IsFiniteMeasureOnCompacts η] [SFinite η] (hq : Continuous q)
    (f : T × X → ℂ) (hc : Continuous f) (hs : HasCompactSupport f)
    (k : T × Y → ℂ) (hk : Continuous k) :
    (∫ p, f p * k (p.1, q p.2) ∂η.prod μ) =
      ∫ p, (∫ x, f (p.1,x) ∂ν p.2) * k p ∂η.prod ρ := by
  have hg := continuous_fiber_integral ν (fun g hg hs' => (hd.2 g hg hs').1) f hc hs
  have hgs := compact_support_fiber_integral ν q hq hd.1 hs
  have hi := (hc.mul (hk.comp (continuous_fst.prodMk (hq.comp continuous_snd)))).integrable_of_hasCompactSupport
    (μ := η.prod μ) hs.mul_right
  have hj := (hg.mul hk).integrable_of_hasCompactSupport (μ := η.prod ρ) hgs.mul_right
  erw [MeasureTheory.integral_prod _ hi, MeasureTheory.integral_prod _ hj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact (hd.2 _ (hc.comp (continuous_const.prodMk continuous_id')) (compact_support_section hs t)).2
    (fun y => k (t,y)) (hk.comp (continuous_const.prodMk continuous_id'))

end Langlands.Global.WeilSiegel
