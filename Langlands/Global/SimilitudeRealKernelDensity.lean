import Langlands.Global.SimilitudeRealExponentialProduct
import Langlands.Global.SimilitudeRealSplitTraceForm

/-! # Real exponential volume ratios at the special unitary kernel -/

noncomputable section

open Filter Langlands.LinearLieGroup MeasureTheory Metric Set
open scoped TensorProduct Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] {G : Subgroup Aˣ} {L : Submodule ℝ A}
  (h : IsExpLieAlgebra G L)

/-- In any basis, the images of sufficiently small exponential boxes are open. -/
theorem eventually_isOpen_exponentialBox {d : ℕ} (b : Module.Basis (Fin d) ℝ L) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsOpen (h.exponentialBox b ε) := by
  let e := b.equivFun.symm.toContinuousLinearEquiv
  let chart := h.chart (1 : G)
  have h0 : (0 : L) ∈ chart.target := h.zero_mem_nhd
  have hn : e ⁻¹' chart.target ∈ 𝓝 (0 : Fin d → ℝ) :=
    (chart.open_target.preimage e.continuous).mem_nhds (by simpa only [mem_preimage, map_zero])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hsub : e '' ball 0 ε ⊆ chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hball (ball_subset_ball hε.2.le hx)
  have he : IsOpen (e '' ball 0 ε) := e.toHomeomorph.isOpenMap _ isOpen_ball
  have ho := chart.symm.isOpen_image_of_subset_source he hsub
  rw [image_image] at ho
  change IsOpen ((fun x : Fin d → ℝ => (1 : G) * h.expG (b.equivFun.symm x)) '' ball 0 ε) at ho
  simpa only [one_mul, exponentialBox, Function.comp_apply] using ho

omit [FiniteDimensional ℝ A] in
/-- Every exponential box is contained in the compact image of the closed coordinate box. -/
theorem exponentialBox_subset_compact {d : ℕ} (b : Module.Basis (Fin d) ℝ L)
    (ε : ℝ) : ∃ C : Set G, IsCompact C ∧ h.exponentialBox b ε ⊆ C := by
  let e := b.equivFun.symm.toContinuousLinearEquiv
  refine ⟨(h.expG ∘ e) '' closedBall 0 ε, ?_, ?_⟩
  · exact (isCompact_closedBall _ _).image (h.continuous_expG.comp e.continuous)
  · exact image_mono ball_subset_closedBall

end Langlands.LinearLieGroup.IsExpLieAlgebra

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]

local notation "BR" => ℝ ⊗[ℚ] B

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR

section Slice

variable {ρ : AlgebraInvolution ℚ B} {μ : Measure ρ.realSlice} {c : ℝ}

/-- The slice trace-density limit in a basis with an arbitrary finite coordinate count. -/
theorem HasSliceTraceDensity.tendsto_basis (h : ρ.HasSliceTraceDensity μ c) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ ρ.realSkew) :
    Tendsto (fun ε : ℝ => μ.real (ρ.realSliceExponentialBox b ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(ρ.realSkewTraceForm.toMatrix b).det|)) := by
  have hd : d = Module.finrank ℝ ρ.realSkew := by
    simpa using (Module.finrank_eq_card_basis b).symm
  subst d
  have hgram : ρ.realSkewTraceForm.toMatrix b =
      Matrix.of (fun i j => LinearMap.trace ℝ BR
        (LinearMap.mulLeft ℝ ((b i : BR) * (b j : BR)))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hgram]
  apply (h b).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [measureReal_def, ρ.realSliceExponentialBox_eq b hε]
  rfl

/-- Sufficiently small slice exponential boxes in any basis are open. -/
theorem eventually_isOpen_realSliceExponentialBox {d : ℕ}
    (b : Module.Basis (Fin d) ℝ ρ.realSkew) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsOpen (ρ.realSliceExponentialBox b ε) := by
  filter_upwards [ρ.isExpLieAlgebra_realSliceUnits.eventually_isOpen_exponentialBox b] with ε hε
  exact hε.preimage ρ.realSliceUnitsEquiv.continuous

end Slice

variable (σ ρ : AlgebraInvolution ℚ B) {μ : Measure ρ.realSlice}

private local instance : MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance : BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

/-- The real special unitary group has Haar measure with trace density one. -/
theorem exists_realSpecialUnitaryTraceHaar :
    ∃ η : Measure (σ.realSpecialUnitaryUnits ρ), η.IsHaarMeasure ∧
      (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).HasExponentialDensity
        η ρ.realSpecialUnitaryLieTraceForm 1 :=
  (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exists_normalizedExponentialHaar
    _ ρ.realSplitTraceForms_nondegenerate.2

/-- Haar measure on the real special unitary group with trace density one. -/
def realSpecialUnitaryTraceHaar : Measure (σ.realSpecialUnitaryUnits ρ) :=
  Classical.choose (σ.exists_realSpecialUnitaryTraceHaar ρ)

theorem realSpecialUnitaryTraceHaar_spec :
    (σ.realSpecialUnitaryTraceHaar ρ).IsHaarMeasure ∧
      (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).HasExponentialDensity
        (σ.realSpecialUnitaryTraceHaar ρ) ρ.realSpecialUnitaryLieTraceForm 1 :=
  Classical.choose_spec (σ.exists_realSpecialUnitaryTraceHaar ρ)

/-- The ratio of volumes of the real slice and kernel exponential boxes,
divided by the central coordinate volume, tends to the central trace density. -/
theorem tendsto_realSlice_specialUnitary_box_ratio
    {η : Measure (σ.realSpecialUnitaryUnits ρ)}
    (hμ : ρ.HasSliceTraceDensity μ 1)
    (hη : (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).HasExponentialDensity
      η ρ.realSpecialUnitaryLieTraceForm 1)
    {d e : ℕ} (bZ : Module.Basis (Fin d) ℝ ρ.realCentralSkew)
    (bS : Module.Basis (Fin e) ℝ (ρ.rationalSpecialUnitaryLie.baseChange ℝ)) :
    Tendsto (fun ε : ℝ =>
      μ.real (ρ.realSliceExponentialBox
        (((bZ.prod bS).map ρ.realSkewSumEquiv).reindex finSumFinEquiv) ε) /
      η.real ((σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bS ε) /
      (2 * ε) ^ d) (𝓝[>] 0)
      (𝓝 (Real.sqrt |(ρ.realCentralSkewTraceForm.toMatrix bZ).det|)) := by
  let b := ((bZ.prod bS).map ρ.realSkewSumEquiv).reindex finSumFinEquiv
  let Z := Real.sqrt |(ρ.realCentralSkewTraceForm.toMatrix bZ).det|
  let S := Real.sqrt |(ρ.realSpecialUnitaryLieTraceForm.toMatrix bS).det|
  have hS : 0 < S := Real.sqrt_pos.2 (abs_pos.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bS).mp
      ρ.realSplitTraceForms_nondegenerate.2))
  have hg : Real.sqrt |(ρ.realSkewTraceForm.toMatrix b).det| = Z * S := by
    rw [ρ.det_realSkewTraceForm_prod bZ bS, abs_mul, Real.sqrt_mul (abs_nonneg _)]
  have hn := hμ.tendsto_basis b
  rw [one_mul, hg] at hn
  have hd := IsExpLieAlgebra.HasExponentialDensity.tendsto_basis
    (σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ) hη bS
  rw [one_mul] at hd
  change Tendsto _ _ (𝓝 S) at hd
  have hr := hn.div hd hS.ne'
  rw [mul_div_cancel_right₀ _ hS.ne'] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin, hd.eventually (Ioi_mem_nhds hS)] with ε hε hpos
  have hε' : 0 < ε := hε
  have hcoord : 0 < 2 * ε := mul_pos (by norm_num) hε'
  have hm : η.real ((σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bS ε) ≠ 0 := by
    intro hz
    change 0 < η.real ((σ.isExpLieAlgebra_realSpecialUnitaryUnits ρ).exponentialBox bS ε) /
      (2 * ε) ^ e at hpos
    rw [hz, zero_div] at hpos
    exact lt_irrefl _ hpos
  simp only [Pi.div_apply, pow_add, b]
  field_simp [hcoord.ne', hm]

end Langlands.Shimura.AlgebraInvolution
