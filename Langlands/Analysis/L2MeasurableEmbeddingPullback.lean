import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! # Pullback on `L²` along a measurable embedding -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace Langlands.Analysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {e : X → Y} (he : MeasurableEmbedding e) (μ : Measure Y)

include he

theorem quasiMeasurePreserving_comap_of_embedding :
    QuasiMeasurePreserving e (μ.comap e) μ :=
  ⟨he.measurable, by
    rw [he.map_comap]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩

private theorem memLp_comp_comap_of_embedding (f : Lp ℂ 2 μ) :
    MemLp (fun x => f (e x)) 2 (μ.comap e) := by
  apply he.memLp_map_measure_iff.mp
  rw [he.map_comap]
  exact (Lp.memLp f).restrict _

/-- Pull back a square-integrable function along a measurable embedding.
The source measure is the pullback of the ambient measure. -/
def l2Pullback : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.comap e) := by
  let hLp := memLp_comp_comap_of_embedding he μ
  let R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.comap e) :=
    { toFun := fun f => (hLp f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hLp (f + g)).coeFn_toLp, (hLp f).coeFn_toLp, (hLp g).coeFn_toLp,
          (quasiMeasurePreserving_comap_of_embedding he μ).ae_eq_comp (Lp.coeFn_add f g),
          Lp.coeFn_add ((hLp f).toLp _) ((hLp g).toLp _)] with x hfg hf hg hadd hsum
        simp only [Pi.add_apply, Function.comp_apply] at hadd hsum
        rw [hfg, hsum, hf, hg]
        exact hadd
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hLp (c • f)).coeFn_toLp, (hLp f).coeFn_toLp,
          (quasiMeasurePreserving_comap_of_embedding he μ).ae_eq_comp (Lp.coeFn_smul c f),
          Lp.coeFn_smul c ((hLp f).toLp _)] with x hcf hf hsmul hmul
        simp only [Pi.smul_apply, Function.comp_apply] at hsmul hmul
        rw [hcf, RingHom.id_apply, hmul, hf]
        exact hsmul }
  refine R.mkContinuous 1 (fun f => ?_)
  change ‖(hLp f).toLp _‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hLp f).coeFn_toLp]
  change (eLpNorm (f ∘ e) 2 (μ.comap e)).toReal ≤ _
  rw [← he.eLpNorm_map_measure, he.map_comap]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_restrict_le f 2 μ _)

theorem coeFn_l2Pullback (f : Lp ℂ 2 μ) :
    (l2Pullback he μ f : X → ℂ) =ᵐ[μ.comap e] fun x => f (e x) :=
  (memLp_comp_comap_of_embedding he μ f).coeFn_toLp

theorem l2Pullback_eq_zero_iff (f : Lp ℂ 2 μ) :
    l2Pullback he μ f = 0 ↔ (f : Y → ℂ) =ᵐ[μ.restrict (range e)] 0 := by
  rw [← he.map_comap, show ((f : Y → ℂ) =ᵐ[(μ.comap e).map e] 0) ↔
    ∀ᵐ x ∂(μ.comap e), f (e x) = 0 from he.ae_map_iff]
  constructor
  · intro h
    have hv := (coeFn_l2Pullback he μ f).symm
    rw [h] at hv
    exact hv.trans (Lp.coeFn_zero ℂ 2 _)
  · intro h
    have h' : (fun x => f (e x)) =ᵐ[μ.comap e] 0 := h
    exact Lp.ext ((coeFn_l2Pullback he μ f).trans (h'.trans (Lp.coeFn_zero ℂ 2 _).symm))

end Langlands.Analysis
