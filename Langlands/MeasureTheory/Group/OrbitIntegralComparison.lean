import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-! # Orbit integrals of a unimodular group and integrals on the space

Let a group `H` with a left- and right-invariant measure `μ` act on a measure space `(X, ν)`
by measure-preserving maps, and suppose that `ν`-almost every point is `s(x) · x₀` for one
base point `x₀`. Then for measurable `Φ, ψ ≥ 0`,
`(∫_H Φ(g · x₀) dμ) (∫_X ψ dν) = (∫_H ψ(g⁻¹ · x₀) dμ) (∫_X Φ dν)`
(`lintegral_orbit_mul_lintegral_eq`). Taking `Φ` the indicator of a set of positive finite
measure expresses the orbit integral of any `ψ` through its integral on `X`
(`lintegral_orbit_inv_eq`). The action law is needed only at the base point and inverses only
almost everywhere, so that partially defined actions, such as fractional linear maps, are
covered. -/

noncomputable section

open MeasureTheory

open scoped ENNReal

set_option autoImplicit false

namespace Langlands

variable {H X : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [MeasurableSpace X] {μ : Measure H} {ν : Measure X}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] [SFinite ν]

/-- The orbit integral comparison: for a unimodular measure `μ` on `H` acting on `(X, ν)` by
measure-preserving maps with `ν`-almost every point in the orbit of `x₀`,
`(∫_H Φ(g · x₀) dμ) (∫_X ψ dν) = (∫_H ψ(g⁻¹ · x₀) dμ) (∫_X Φ dν)`. -/
theorem lintegral_orbit_mul_lintegral_eq (act : H → X → X)
    (hact : Measurable fun p : H × X => act p.1 p.2)
    (hpres : ∀ g, MeasurePreserving (act g) ν ν)
    (hinv : ∀ g, ∀ᵐ x ∂ν, act g⁻¹ (act g x) = x)
    (x₀ : X) (s : X → H) (hs : ∀ᵐ x ∂ν, act (s x) x₀ = x)
    (hmul : ∀ g h, act g (act h x₀) = act (g * h) x₀)
    {Φ ψ : X → ℝ≥0∞} (hΦ : Measurable Φ) (hψ : Measurable ψ) :
    (∫⁻ g, Φ (act g x₀) ∂μ) * ∫⁻ x, ψ x ∂ν =
      (∫⁻ g, ψ (act g⁻¹ x₀) ∂μ) * ∫⁻ x, Φ x ∂ν := by
  have hF : Measurable (Function.uncurry fun (g : H) (x : X) => ψ (act g⁻¹ x) * Φ x) :=
    (hψ.comp (hact.comp (measurable_fst.inv.prodMk measurable_snd))).mul
      (hΦ.comp measurable_snd)
  have hG : Measurable (Function.uncurry fun (g : H) (x : X) => ψ x * Φ (act g x)) :=
    (hψ.comp measurable_snd).mul (hΦ.comp hact)
  have ha (g : H) : ∫⁻ x, ψ (act g⁻¹ x) * Φ x ∂ν = ∫⁻ x, ψ x * Φ (act g x) ∂ν := by
    have hm : Measurable fun x => ψ (act g⁻¹ x) * Φ x :=
      (hψ.comp (hact.comp (measurable_const.prodMk measurable_id))).mul hΦ
    refine ((hpres g).lintegral_comp hm).symm.trans (lintegral_congr_ae ?_)
    filter_upwards [hinv g] with x hx
    simp only [hx]
  have hJ : ∀ᵐ x ∂ν, ∫⁻ g, Φ (act g x) ∂μ = ∫⁻ g, Φ (act g x₀) ∂μ := by
    filter_upwards [hs] with x hx
    rw [← hx]
    simp_rw [hmul]
    exact lintegral_mul_right_eq_self (fun g => Φ (act g x₀)) (s x)
  have hc : ∀ᵐ x ∂ν, ∫⁻ g, ψ (act g⁻¹ x) ∂μ = ∫⁻ g, ψ (act g⁻¹ x₀) ∂μ := by
    filter_upwards [hs] with x hx
    rw [← hx]
    simp_rw [hmul]
    have h := lintegral_mul_left_eq_self (μ := μ) (fun g => ψ (act (g⁻¹ * s x) x₀)) (s x)
    simp only [mul_inv_rev, inv_mul_cancel_right] at h
    exact h.symm
  calc (∫⁻ g, Φ (act g x₀) ∂μ) * ∫⁻ x, ψ x ∂ν
      = ∫⁻ x, ψ x * ∫⁻ g, Φ (act g x₀) ∂μ ∂ν := by
        rw [lintegral_mul_const _ hψ, mul_comm]
    _ = ∫⁻ x, ψ x * ∫⁻ g, Φ (act g x) ∂μ ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hJ] with x hx
        rw [hx]
    _ = ∫⁻ x, ∫⁻ g, ψ x * Φ (act g x) ∂μ ∂ν := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun g => Φ (act g x) :=
          hΦ.comp (hact.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_const_mul _ hm]
    _ = ∫⁻ g, ∫⁻ x, ψ x * Φ (act g x) ∂ν ∂μ :=
        (lintegral_lintegral_swap hG.aemeasurable).symm
    _ = ∫⁻ g, ∫⁻ x, ψ (act g⁻¹ x) * Φ x ∂ν ∂μ := by
        refine lintegral_congr fun g => ?_
        rw [ha]
    _ = ∫⁻ x, ∫⁻ g, ψ (act g⁻¹ x) * Φ x ∂μ ∂ν := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ x, (∫⁻ g, ψ (act g⁻¹ x) ∂μ) * Φ x ∂ν := by
        refine lintegral_congr fun x => ?_
        have hm : Measurable fun g => ψ (act g⁻¹ x) :=
          hψ.comp (hact.comp (measurable_inv.prodMk measurable_const))
        rw [lintegral_mul_const _ hm]
    _ = ∫⁻ x, (∫⁻ g, ψ (act g⁻¹ x₀) ∂μ) * Φ x ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hc] with x hx
        rw [hx]
    _ = (∫⁻ g, ψ (act g⁻¹ x₀) ∂μ) * ∫⁻ x, Φ x ∂ν := lintegral_const_mul _ hΦ

/-- The orbit integral of `ψ` is a fixed multiple of its integral on `X`: for a measurable set
`K` with `0 < ν K < ∞`, `∫_H ψ(g⁻¹ · x₀) dμ = μ{g : g · x₀ ∈ K} / ν K · ∫_X ψ dν`. -/
theorem lintegral_orbit_inv_eq (act : H → X → X)
    (hact : Measurable fun p : H × X => act p.1 p.2)
    (hpres : ∀ g, MeasurePreserving (act g) ν ν)
    (hinv : ∀ g, ∀ᵐ x ∂ν, act g⁻¹ (act g x) = x)
    (x₀ : X) (s : X → H) (hs : ∀ᵐ x ∂ν, act (s x) x₀ = x)
    (hmul : ∀ g h, act g (act h x₀) = act (g * h) x₀)
    {K : Set X} (hK : MeasurableSet K) (hK0 : ν K ≠ 0) (hKtop : ν K ≠ ⊤)
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, ψ (act g⁻¹ x₀) ∂μ = μ ((fun g => act g x₀) ⁻¹' K) / ν K * ∫⁻ x, ψ x ∂ν := by
  have horb : Measurable fun g => act g x₀ := hact.comp (measurable_id.prodMk measurable_const)
  have h := lintegral_orbit_mul_lintegral_eq (μ := μ) act hact hpres hinv x₀ s hs hmul
    (measurable_one.indicator hK) hψ
  have hind : (fun g => K.indicator (1 : X → ℝ≥0∞) (act g x₀)) =
      ((fun g => act g x₀) ⁻¹' K).indicator 1 := by
    funext g
    by_cases hg : act g x₀ ∈ K
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ (fun g => act g x₀) ⁻¹' K
        from hg)]
      rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (show g ∉ (fun g => act g x₀) ⁻¹' K
        from hg)]
  rw [hind, lintegral_indicator_one (horb hK), lintegral_indicator_one hK] at h
  rw [← ENNReal.mul_div_right_comm, ENNReal.eq_div_iff hK0 hKtop, mul_comm, h]

end Langlands
