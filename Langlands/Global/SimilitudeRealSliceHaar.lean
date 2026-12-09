import Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity
import Langlands.Global.SimilitudeRealSliceLie
import Langlands.Global.SimilitudeTraceNondegenerate

/-! # Real slice Haar density -/

noncomputable section

open Filter Langlands.LinearLieGroup MeasureTheory Metric Set
open scoped TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [Nontrivial B]

local notation "BR" => (ℝ ⊗[ℚ] B)

private local instance : TopologicalSpace BR := moduleTopology ℝ BR
private local instance : IsModuleTopology ℝ BR := ⟨rfl⟩
private local instance : NormedRing BR := BaseChange.finiteAlgebraNormedRing ℝ BR
private local instance : NormedAlgebra ℝ BR := BaseChange.finiteAlgebraNormedAlgebra ℝ BR
private local instance : CompleteSpace BR := FiniteDimensional.complete ℝ BR

private local instance (σ : AlgebraInvolution ℚ B) : MeasurableSpace σ.realSliceUnits := borel _
private local instance (σ : AlgebraInvolution ℚ B) : BorelSpace σ.realSliceUnits := ⟨rfl⟩

/-- The exponential box on the real slice, using the given coordinates on the skew subspace. -/
def realSliceExponentialBox (σ : AlgebraInvolution ℚ B) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ σ.realSkew) (ε : ℝ) : Set σ.realSlice :=
  σ.realSliceUnitsEquiv ⁻¹' (σ.isExpLieAlgebra_realSliceUnits.exponentialBox b ε)

/-- At positive half-width, the transported exponential box is the set tested in the
real trace density definition. -/
theorem realSliceExponentialBox_eq (σ : AlgebraInvolution ℚ B) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ σ.realSkew) {ε : ℝ} (hε : 0 < ε) :
    σ.realSliceExponentialBox b ε =
      {g | (σ.realSliceUnit g : BR) ∈ (fun X : σ.realSkew => NormedSpace.exp (X : BR)) ''
        {X | ∀ i, |b.repr X i| < ε}} := by
  have hbox (t : Fin d → ℝ) : t ∈ ball (0 : Fin d → ℝ) ε ↔ ∀ i, |t i| < ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    simp only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
  ext g
  constructor
  · rintro ⟨t, ht, hg⟩
    refine ⟨b.equivFun.symm t, ?_, ?_⟩
    · change ∀ i, |b.equivFun (b.equivFun.symm t) i| < ε
      rwa [LinearEquiv.apply_symm_apply, ← hbox t]
    · exact congrArg (fun u : σ.realSliceUnits => ((u : BRˣ) : BR)) hg
  · rintro ⟨X, hX, hg⟩
    refine ⟨b.equivFun X, (hbox _).mpr hX, Subtype.ext (Units.ext ?_)⟩
    change NormedSpace.exp ((b.equivFun.symm (b.equivFun X) : σ.realSkew) : BR) =
      (σ.realSliceUnit g : BR)
    rwa [LinearEquiv.symm_apply_apply]

private theorem hasSliceTraceDensity_iff (σ : AlgebraInvolution ℚ B)
    {μ : Measure σ.realSlice} {c : ℝ} :
    σ.HasSliceTraceDensity μ c ↔
      σ.isExpLieAlgebra_realSliceUnits.HasExponentialDensity (μ.map σ.realSliceUnitsEquiv)
        σ.realSkewTraceForm c := by
  let f := σ.realSliceUnitsEquiv.toHomeomorph.toMeasurableEquiv
  let d := Module.finrank ℝ σ.realSkew
  have hgram (b : Module.Basis (Fin d) ℝ σ.realSkew) :
      LinearMap.BilinForm.toMatrix b σ.realSkewTraceForm =
        Matrix.of (fun i j => LinearMap.trace ℝ BR
          (LinearMap.mulLeft ℝ ((b i : BR) * (b j : BR)))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have he (b : Module.Basis (Fin d) ℝ σ.realSkew) :
      (fun ε : ℝ => (μ.map f).real (σ.isExpLieAlgebra_realSliceUnits.exponentialBox b ε) /
        (2 * ε) ^ d) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => (μ {g | (σ.realSliceUnit g : BR) ∈
        (fun X : σ.realSkew => NormedSpace.exp (X : BR)) ''
          {X | ∀ i, |b.repr X i| < ε}}).toReal / (2 * ε) ^ d) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [measureReal_def, MeasurableEquiv.map_apply]
    change (μ (σ.realSliceExponentialBox b ε)).toReal / (2 * ε) ^ d = _
    rw [σ.realSliceExponentialBox_eq b hε]
  constructor
  · intro h b
    rw [hgram]
    exact (h b).congr' (he b).symm
  · intro h b
    have hb := h b
    rw [hgram] at hb
    exact hb.congr' (he b)

variable [IsSimpleRing B]

omit [Nontrivial B] in
/-- Every Haar measure on the real slice has a positive density relative to the regular trace. -/
theorem exists_hasSliceTraceDensity (σ : AlgebraInvolution ℚ B)
    (μ : Measure σ.realSlice) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ σ.HasSliceTraceDensity μ c := by
  let f := σ.realSliceUnitsEquiv
  let : (μ.map f).IsHaarMeasure := f.isHaarMeasure_map μ
  obtain ⟨c, hc, h⟩ := σ.isExpLieAlgebra_realSliceUnits.exists_hasExponentialDensity
    (μ.map f) σ.realSkewTraceForm σ.realSkewTraceForm_nondegenerate
  exact ⟨c, hc, (σ.hasSliceTraceDensity_iff).mpr h⟩

omit [Nontrivial B] in
/-- The trace density scale is unique. -/
theorem HasSliceTraceDensity.scale_unique {σ : AlgebraInvolution ℚ B}
    {μ : Measure σ.realSlice} {c c' : ℝ}
    (h : σ.HasSliceTraceDensity μ c) (h' : σ.HasSliceTraceDensity μ c') : c = c' := by
  let b := Module.finBasis ℝ σ.realSkew
  have hm := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    σ.realSkewTraceForm_nondegenerate
  exact mul_right_cancel₀ (Real.sqrt_pos.2 (abs_pos.2 hm)).ne'
    (tendsto_nhds_unique ((σ.hasSliceTraceDensity_iff.mp h) b)
      ((σ.hasSliceTraceDensity_iff.mp h') b))

omit [Nontrivial B] in
/-- A Haar measure with a real trace density has positive density scale. -/
theorem HasSliceTraceDensity.pos {σ : AlgebraInvolution ℚ B} {μ : Measure σ.realSlice}
    [μ.IsHaarMeasure] {c : ℝ} (h : σ.HasSliceTraceDensity μ c) : 0 < c := by
  obtain ⟨c', hc', h'⟩ := σ.exists_hasSliceTraceDensity μ
  rwa [h.scale_unique h']

omit [Nontrivial B] in
/-- Haar measures on the same real slice with the same trace density agree. -/
theorem HasSliceTraceDensity.haar_eq {σ : AlgebraInvolution ℚ B}
    {μ ν : Measure σ.realSlice} [μ.IsHaarMeasure] [ν.IsHaarMeasure] {c : ℝ}
    (h : σ.HasSliceTraceDensity μ c) (h' : σ.HasSliceTraceDensity ν c) : ν = μ := by
  let f := σ.realSliceUnitsEquiv
  let : (μ.map f).IsHaarMeasure := f.isHaarMeasure_map μ
  let : (ν.map f).IsHaarMeasure := f.isHaarMeasure_map ν
  apply f.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_injective
  change ν.map f = μ.map f
  exact σ.isExpLieAlgebra_realSliceUnits.eq_of_hasExponentialDensity
    σ.realSkewTraceForm_nondegenerate h.pos (σ.hasSliceTraceDensity_iff.mp h)
      (σ.hasSliceTraceDensity_iff.mp h')

end Langlands.Shimura.AlgebraInvolution
