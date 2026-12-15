import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped Pointwise

namespace Langlands.KazhdanPatterson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ] (H : G → ℝ) (a : ℝ → G)

private def window : ℝ → ℂ := fun t =>
  ((⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume t : ℝ)

private theorem window_cont : Continuous window :=
  Complex.continuous_ofReal.comp (ContDiffBump.continuous_normed _)

private theorem window_compact : HasCompactSupport window :=
  (ContDiffBump.hasCompactSupport_normed _).comp_left (g := Complex.ofReal) (by simp)

private theorem window_integral : ∫ t, window t = 1 := by
  simp only [window, integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]

/-- Density obtained by shifting a compactly supported function along a real height. -/
def kpHeightDensity (f : G → ℂ) (t : ℝ) : ℂ :=
  ∫ g, window (t - H g) * f (a (t - H g) * g) ∂μ

variable (hH : Continuous H) (ha : Continuous a) (hs : ∀ t g, H (a t * g) = t + H g)

private def carrier (S : Set G) : Set G := (a '' tsupport window)⁻¹ * S

include ha in
omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem carrier_compact {S : Set G} (hS : IsCompact S) : IsCompact (carrier a S) :=
  (window_compact.isCompact.image ha).inv.mul hS

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem mem_carrier {f : G → ℂ} {S : Set G} (hf : support f ⊆ S) {u : ℝ} {g : G}
    (hne : window u * f (a u * g) ≠ 0) : g ∈ carrier a S := by
  have hw : u ∈ tsupport window := subset_tsupport _ (left_ne_zero_of_mul hne)
  exact ⟨(a u)⁻¹, inv_mem_inv.mpr (mem_image_of_mem a hw), a u * g,
    hf (right_ne_zero_of_mul hne), inv_mul_cancel_left _ _⟩

include hs in
omit [TopologicalSpace G] [IsTopologicalGroup G]
  [BorelSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure] [SFinite μ] in
theorem kpHeightDensity_eq_zero {f : G → ℂ} {S : Set G} (hf : support f ⊆ S) {t : ℝ}
    (ht : t ∉ H '' S) : kpHeightDensity μ H a f t = 0 := by
  unfold kpHeightDensity
  refine (integral_congr_ae (ae_of_all _ ?_)).trans (integral_zero G ℂ)
  intro g
  by_contra hn
  exact ht ⟨_, hf (right_ne_zero_of_mul hn), (hs _ _).trans (sub_add_cancel _ _)⟩

include hH ha in
omit [SecondCountableTopology G] [SFinite μ] in
theorem continuous_kpHeightDensity [LocallyCompactSpace G] {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → G → ℂ} (hf : Continuous (uncurry f))
    {S : Set G} (hS : IsCompact S) (hfS : ∀ x, support (f x) ⊆ S) :
    Continuous (fun p : X × ℝ => kpHeightDensity μ H a (f p.1) p.2) := by
  let F := fun (p : X × ℝ) (g : G) => window (p.2 - H g) * f p.1 (a (p.2 - H g) * g)
  have he (p : X × ℝ) : kpHeightDensity μ H a (f p.1) p.2 = ∫ g in carrier a S, F p g ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    exact Classical.byContradiction fun hn => hg (mem_carrier a (hfS p.1) hn)
  have hc : Continuous (uncurry F) := by
    have hu : Continuous (fun q : (X × ℝ) × G => q.1.2 - H q.2) := by fun_prop
    exact (window_cont.comp hu).mul (hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((ha.comp hu).mul continuous_snd)))
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hc (carrier_compact a ha hS)


include hH ha hs in
/-- The height density represents the pushforward against every continuous weight. -/
theorem integral_kpHeightDensity_mul {f : G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    ∫ t, kpHeightDensity μ H a f t * ψ t = ∫ g, f g * ψ (H g) ∂μ := by
  let F := fun (u : ℝ) (g : G) => window u * (f (a u * g) * ψ (H (a u * g)))
  have hc : Continuous (uncurry F) := by
    have hw := window_cont
    unfold F uncurry
    fun_prop
  have hk : HasCompactSupport (uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (window_compact.isCompact.prod (carrier_compact a ha hf'.isCompact))
    rintro ⟨u, g⟩ h
    change window u * (f (a u * g) * ψ (H (a u * g))) ≠ 0 at h
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul h), mem_carrier a (u := u) (subset_tsupport f) ?_⟩
    exact mul_ne_zero (left_ne_zero_of_mul h) (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  let e : (ℝ × G) ≃ₜ ℝ × G :=
    { toFun := fun p => (p.1 - H p.2, p.2)
      invFun := fun p => (p.1 + H p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ht : Integrable (uncurry fun t g => F (t - H g) g) (volume.prod μ) :=
    (hc.comp e.continuous).integrable_of_hasCompactSupport (hk.comp_homeomorph e)
  calc
    _ = ∫ t, ∫ g, F (t - H g) g ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [kpHeightDensity, ← integral_mul_const, F, hs, sub_add_cancel, mul_assoc]
    _ = ∫ g, (∫ t, F (t - H g) g) ∂μ := integral_integral_swap ht
    _ = ∫ g, (∫ u, F u g) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      exact integral_add_right_eq_self (fun u => F u g) (-H g)
    _ = ∫ u, ∫ g, F u g ∂μ := (integral_integral_swap
      (μ := volume) (ν := μ) (f := F) (hc.integrable_of_hasCompactSupport hk)).symm
    _ = ∫ u, window u * (∫ g, f g * ψ (H g) ∂μ) := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [F]
      rw [integral_const_mul, integral_mul_left_eq_self (fun g => f g * ψ (H g)) (a u)]
    _ = _ := by rw [integral_mul_const, window_integral, one_mul]

end Langlands.KazhdanPatterson
