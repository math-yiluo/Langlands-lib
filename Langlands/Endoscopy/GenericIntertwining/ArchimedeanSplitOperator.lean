import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitDecay

/-! # The archimedean split intertwiner on continuous sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier.Split

open Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis MeasureTheory Filter
  Asymptotics Complex SL2
open scoped _root_.Topology Pointwise

open private PowerKernel.power_tail from Langlands.Endoscopy.GenericIntertwining.ArchimedeanPower

variable {F : Type*} [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  {f : G F → ℂ} {a : ℝ}

/-- Domination uniform over compact sets of right translates. -/
theorem UpperNorm.compact_bound (h : UpperNorm a f) (hf : Continuous f)
    {K : Set (G F)} (hK : IsCompact K) : ∃ C : ℝ, ∀ g ∈ K, ∀ x : F,
      ‖f (chart x * g)‖ ≤ (max 1 ‖x‖) ^ (-a) * C := by
  have hB := isCompact_closedBall (0 : F) 1
  have hS := ((hB.image continuous_chart).union (hB.image continuous_lower)).mul hK
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun g hg x => ?_⟩
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [max_eq_left hx, Real.one_rpow, one_mul]
    exact hC _ (Set.mul_mem_mul (Or.inl ⟨x, by simpa [Metric.mem_closedBall] using hx, rfl⟩) hg)
  · have hpos := lt_of_lt_of_le zero_lt_one hx
    rw [max_eq_right hx, h.chart_mul (norm_pos_iff.mp hpos)]
    refine mul_le_mul_of_nonneg_left (hC _ (Set.mul_mem_mul (Or.inr ⟨x⁻¹, ?_, rfl⟩) hg))
      (Real.rpow_nonneg (norm_nonneg _) _)
    simpa [Metric.mem_closedBall] using inv_le_one_of_one_le₀ hx

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)

theorem UpperNorm.intertwine_integrable (h : UpperNorm a f) (hf : Continuous f)
    (ha : (Module.finrank ℝ F : ℝ) < a) (g : G F) :
    Integrable (fun x => f (chart x * g)) μ.measure := by
  have hg : UpperNorm a (fun y => f (y * g)) := fun x y z => by
    dsimp only
    rw [mul_assoc, h]
  exact hg.integrable μ.measure (hf.comp (continuous_id.mul continuous_const)) ha

private theorem integrable_max (ha : (Module.finrank ℝ F : ℝ) < a) :
    Integrable (fun x : F => (max 1 ‖x‖) ^ (-a)) μ.measure := by
  have hc : Continuous (fun x : F => (max 1 ‖x‖) ^ (-a)) :=
    (continuous_const.max continuous_norm).rpow_const fun x =>
      Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  refine hc.locallyIntegrable.integrable_of_isBigO_cocompact (g := fun x => ‖x‖ ^ (-a))
    ?_ (PowerKernel.power_tail μ.measure (neg_lt_neg ha))
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
  rw [max_eq_right hx, one_mul]

theorem UpperNorm.continuous_intertwine (h : UpperNorm a f) (hf : Continuous f)
    (ha : (Module.finrank ℝ F : ℝ) < a) : Continuous (SL2.intertwine μ f) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → F))
  have : FirstCountableTopology (G F) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  have : LocallyCompactSpace (G F) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨K, hK, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨C, hC⟩ := h.compact_bound hf hK
  refine continuousAt_of_dominated (μ := μ.measure) (F := fun g x => f (chart x * g))
    (Eventually.of_forall fun g => (h.intertwine_integrable μ hf ha g).aestronglyMeasurable)
    ?_ ((integrable_max μ ha).mul_const C) ?_
  · filter_upwards [hg] with g' hg'
    exact Eventually.of_forall (hC g' hg')
  · exact Eventually.of_forall fun x => (hf.comp (continuous_const.mul continuous_id)).continuousAt

variable {m : ℕ}

private theorem change_scale (hn : ∀ x : F, |Algebra.norm ℝ x| = ‖x‖ ^ m)
    (x : Fˣ) (u : F → ℂ) :
    (∫ z, u ((↑(x⁻¹ * x⁻¹) : F) * z) ∂μ.measure) =
      (‖(x : F)‖ : ℂ) ^ (2 * m) * ∫ z, u z ∂μ.measure := by
  let c : F := ↑(x⁻¹ * x⁻¹)
  have hc : c ≠ 0 := (x⁻¹ * x⁻¹).ne_zero
  let D := (ContinuousLinearMap.toSpanSingleton F c : F →L[F] F).restrictScalars ℝ
  have hd : ∀ z ∈ Set.univ, HasFDerivWithinAt (fun w : F => c * w) D Set.univ z := by
    intro z _
    rw [show (fun w : F => c * w) = ⇑D from funext fun w => mul_comm c w]
    exact D.hasFDerivAt.hasFDerivWithinAt
  have hdet : |D.det| = (‖(x : F)‖ ^ (2 * m))⁻¹ := by
    change |LinearMap.det (((ContinuousLinearMap.toSpanSingleton F c : F →L[F] F) :
      F →ₗ[F] F).restrictScalars ℝ)| = _
    rw [LinearMap.det_restrictScalars,
      show LinearMap.det ((ContinuousLinearMap.toSpanSingleton F c : F →L[F] F) :
        F →ₗ[F] F) = c from ContinuousLinearMap.det_toSpanSingleton _, hn]
    simp only [c, Units.val_mul, Units.val_inv_eq_inv_val, norm_pow, norm_inv, ← sq, inv_pow, pow_mul]
  have he : (fun z : F => c * z) '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr fun z => ⟨z / c, mul_div_cancel₀ _ hc⟩
  have hi := integral_image_eq_integral_abs_det_fderiv_smul μ.measure MeasurableSet.univ hd
    (mul_right_injective₀ hc).injOn u
  simp only [he, Measure.restrict_univ, hdet, Complex.real_smul, ofReal_inv, ofReal_pow,
    integral_const_mul] at hi
  have hx : (‖(x : F)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero
  rw [hi, mul_inv_cancel_left₀ (pow_ne_zero _ hx)]

/-- The reflected character and parameter for the integral on the full group. -/
theorem UpperLaw.intertwine {χ : Fˣ →ₜ* ℂˣ} {s : ℂ} (h : UpperLaw m χ s f)
    (hn : ∀ x : F, |Algebra.norm ℝ x| = ‖x‖ ^ m) :
    UpperLaw m χ⁻¹ (-s) (SL2.intertwine μ f) := by
  intro x y g
  have he (z : F) : f (chart z * ((upper x y).val * g)) =
      (χ x⁻¹ : ℂ) * (‖(↑x⁻¹ : F)‖ : ℂ) ^ ((m : ℂ) * (s + 1)) *
        f (chart ((↑(x⁻¹ * x⁻¹) : F) * z + y) * g) := by
    rw [← mul_assoc, show (upper x y).val = sl2Diag x * sl2Upper y by rfl,
      chart_mul_diag_upper, mul_assoc]
    exact h x⁻¹ 0 _
  unfold SL2.intertwine
  simp_rw [he]
  rw [integral_const_mul, change_scale μ hn x (fun z => f (chart (z + y) * g)),
    integral_add_right_eq_self (fun z => f (chart z * g)) y, ← mul_assoc]
  have hx : (‖(x : F)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr x.ne_zero
  rw [map_inv, Units.val_inv_eq_inv_val x, norm_inv, ofReal_inv,
    inv_cpow_ofReal_nonneg (norm_nonneg _), mul_assoc (↑((χ x)⁻¹) : ℂ),
    ← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hx]
  push_cast
  rw [show -((m : ℂ) * (s + 1)) + 2 * m = m * (-s + 1) by ring]
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val]

/-- The absolutely convergent integral as a continuous section of reflected induction. -/
structure ReflectedSection (μ : AdditiveHaarMeasure F) (m : ℕ) (χ : Fˣ →ₜ* ℂˣ)
    (s : ℂ) (f : G F → ℂ) : Prop where
  converges : ∀ g : G F, Integrable (fun x => f (chart x * g)) μ.measure
  continuous : Continuous (SL2.intertwine μ f)
  law : UpperLaw m χ⁻¹ (-s) (SL2.intertwine μ f)

theorem UpperLaw.reflectedSection {χ : Fˣ →ₜ* ℂˣ} {s : ℂ} (h : UpperLaw m χ s f)
    (hn : ∀ x : F, |Algebra.norm ℝ x| = ‖x‖ ^ m) (hf : Continuous f)
    (hs : UpperNorm a f) (ha : (Module.finrank ℝ F : ℝ) < a) :
    ReflectedSection μ m χ s f :=
  ⟨hs.intertwine_integrable μ hf ha, hs.continuous_intertwine μ hf ha, h.intertwine μ hn⟩

end Langlands.Endoscopy.GenericIntertwining.RootFourier.Split
