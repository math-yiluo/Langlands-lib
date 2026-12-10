import Langlands.Shimura.Unitary.SignatureBoostTraceHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Complex entry measures in boost coordinates

The boost block carries the product of plane Lebesgue measures. The
squared radius of a single entry pushes this measure to a constant
multiple of Lebesgue measure on the positive half-line.
-/

open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

private theorem volume_preserving_curry {I J X : Type*} [Fintype I] [Fintype J]
    [MeasureSpace X] [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (MeasurableEquiv.curry I J X) volume volume := by
  let e := MeasurableEquiv.curry I J X
  have h : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    have hpre : e.symm ⁻¹' univ.pi s = univ.pi (fun i => univ.pi (fun j => s (i, j))) := by
      ext x
      simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry, Prod.forall]
    rw [e.symm.map_apply, hpre, volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact h.symm

/-- In the canonical measurable space the rectangular boost measure is the
product of complex Lebesgue measures, with the entries indexed by pairs. -/
theorem signatureBoostCrossMeasure_eq_map_curry (m k : ℕ) :
    signatureBoostCrossMeasure (m := m) (k := k) =
      Measure.map (MeasurableEquiv.curry (Fin m) (Fin k) ℂ)
        (volume : Measure (Fin m × Fin k → ℂ)) := by
  let α := Fin m × Fin k
  let e := Equiv.prodAssoc (Fin m) (Fin k) (Fin 2)
  let E := MeasurableEquiv.piCongrLeft (fun _ : α × Fin 2 => ℝ) e.symm
  let C := MeasurableEquiv.curry α (Fin 2) ℝ
  let F : (α → Fin 2 → ℝ) → (α → ℂ) := fun x i => Complex.measurableEquivPi.symm (x i)
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : α × Fin 2 => ℝ) e.symm
  have hC : MeasurePreserving C volume volume := volume_preserving_curry
  have hF : MeasurePreserving F volume volume :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_pi.symm
  have h := hF.comp (hC.comp hE)
  let B := Complex.basisOneI.matrix (Fin m) (Fin k)
  have hB : (B.equivFunL.symm : (Fin m × Fin k × Fin 2 → ℝ) → Matrix (Fin m) (Fin k) ℂ) =
      MeasurableEquiv.curry (Fin m) (Fin k) ℂ ∘ (F ∘ C ∘ E) := by
    funext x i j
    change (B.equivFun.symm x) i j =
      Complex.basisOneI.equivFun.symm (fun t => x (i, j, t))
    rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
    simp [B, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      ite_and]
  rw [signatureBoostCrossMeasure, hB]
  change Measure.map ((MeasurableEquiv.curry (Fin m) (Fin k) ℂ) ∘ (F ∘ C ∘ E)) volume = _
  rw [← Measure.map_map (MeasurableEquiv.curry (Fin m) (Fin k) ℂ).measurable h.measurable,
    h.map_eq]

/-- For a positive weight, the squared complex radius pushes plane
Lebesgue measure to half-line Lebesgue measure times `π / a`. -/
theorem map_volume_mul_norm_sq_complex {a : ℝ} (ha : 0 < a) :
    Measure.map (fun z : ℂ => a * ‖z‖ ^ 2) volume =
      ENNReal.ofReal (Real.pi / a) • (volume : Measure ℝ).restrict (Ioi 0) := by
  let μ := Measure.map (fun z : ℂ => a * ‖z‖ ^ 2) volume
  let ν := ENNReal.ofReal (Real.pi / a) • (volume : Measure ℝ).restrict (Ioi 0)
  have hν (t : ℝ) : ν (Iic t) = ENNReal.ofReal (Real.pi / a) * ENNReal.ofReal t := by
    dsimp only [ν]
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
  have hμ (t : ℝ) : μ (Iic t) = ν (Iic t) := by
    dsimp only [μ]
    rw [hν, Measure.map_apply (by fun_prop) measurableSet_Iic]
    by_cases ht : 0 ≤ t
    · have hta := div_nonneg ht ha.le
      have hpre : (fun z : ℂ => a * ‖z‖ ^ 2) ⁻¹' Iic t = closedBall 0 (Real.sqrt (t / a)) := by
        ext z
        rw [mem_preimage, mem_Iic, mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hta,
          le_div_iff₀ ha, mul_comm a]
      rw [hpre, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
        Real.sq_sqrt hta, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul hta, ← ENNReal.ofReal_mul (div_nonneg Real.pi_pos.le ha.le)]
      congr 1
      ring
    · have hpre : (fun z : ℂ => a * ‖z‖ ^ 2) ⁻¹' Iic t = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro z hz
        have : 0 ≤ a * ‖z‖ ^ 2 := by positivity
        exact ht (this.trans hz)
      rw [hpre, measure_empty, ENNReal.ofReal_of_nonpos (le_of_not_ge ht), mul_zero]
  have hfin (t : ℝ) : ν (Iic t) < ∞ := by
    rw [hν]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine μ.ext_of_Ioc' ν (fun l u _ => ?_) (fun l u hlu => ?_)
  · exact ((measure_mono Ioc_subset_Iic_self).trans_lt ((hμ u).symm ▸ hfin u)).ne
  · rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 hlu.le) nullMeasurableSet_Iic
      ((hμ l).symm ▸ (hfin l).ne), measure_sdiff (Iic_subset_Iic.2 hlu.le) nullMeasurableSet_Iic
      (hfin l).ne, hμ, hμ]

/-- The positively weighted squared radii of the entries of a boost block. -/
def signatureBoostWeightedNormSq {m k : ℕ} (w : Fin m × Fin k → ℝ)
    (B : Matrix (Fin m) (Fin k) ℂ) (i : Fin m × Fin k) : ℝ :=
  w i * ‖B i.1 i.2‖ ^ 2

/-- The product formula for weighted squared radii of the boost entries. -/
theorem map_signatureBoostCrossMeasure_weightedNormSq {m k : ℕ}
    (w : Fin m × Fin k → ℝ) (hw : ∀ i, 0 < w i) :
    Measure.map (signatureBoostWeightedNormSq w) signatureBoostCrossMeasure =
      (∏ i, (Real.pi / w i).toNNReal) •
        (volume : Measure (Fin m × Fin k → ℝ)).restrict (univ.pi fun _ => Ioi 0) := by
  let α := Fin m × Fin k
  let ρ := (volume : Measure ℝ).restrict (Ioi 0)
  let f (i : α) (z : ℂ) := w i * ‖z‖ ^ 2
  let c (i : α) := (Real.pi / w i).toNNReal
  have hf (i : α) : Measurable (f i) := by
    unfold f
    fun_prop
  have hmap (i : α) : (volume : Measure ℂ).map (f i) = c i • ρ :=
    map_volume_mul_norm_sq_complex (hw i)
  let (i : α) : SigmaFinite ((volume : Measure ℂ).map (f i)) :=
    (hmap i).symm ▸ inferInstanceAs (SigmaFinite (c i • ρ))
  rw [signatureBoostCrossMeasure_eq_map_curry]
  let g (B : Fin m → Fin k → ℂ) (i : α) := f i (B i.1 i.2)
  let E := MeasurableEquiv.curry (Fin m) (Fin k) ℂ
  have hg : Measurable g := measurable_pi_iff.2 fun i =>
    (hf i).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
  change Measure.map g (Measure.map E volume) = _
  rw [Measure.map_map hg E.measurable]
  change (Measure.pi (fun _ : α => (volume : Measure ℂ))).map (fun x i => f i (x i)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  simp_rw [hmap]
  have hprod :
      Measure.pi (fun i => c i • ρ) = (∏ i, c i) • Measure.pi (fun _ : α => ρ) := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, Measure.pi_pi]
    simp only [Measure.smul_apply, nnreal_smul_coe_apply, Finset.prod_mul_distrib]
    change (↑(∏ i, c i) : ℝ≥0∞) * _ = _
    rw [ENNReal.ofNNReal_finsetProd]
  rw [hprod]
  change (∏ i, c i) • Measure.pi (fun _ : α => ρ) =
    (∏ i, c i) • (Measure.pi fun _ : α => (volume : Measure ℝ)).restrict (univ.pi fun _ => Ioi 0)
  rw [Measure.restrict_pi_pi]

end

end Langlands.Shimura
