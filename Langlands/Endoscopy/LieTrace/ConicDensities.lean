import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.HarmonicAnalysis.UnitConjugation.FourierDilationDensity

/-! # Local densities and dilations -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.ConicGerm
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open scoped NNReal

section Tests
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

/-- A distribution that has a density at each point. The representative
and the support neighborhood may be chosen separately at each point. -/
def regularDistributions (μ : Measure Y) : Submodule ℂ (Distribution Y) where
  carrier := {D | ∀ y, DensityAt μ D y}
  zero_mem' y := ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0, by simp, by simp⟩
  add_mem' {D E} hD hE y := by
    obtain ⟨U, ho, hu, d, hd, hd'⟩ := hD y
    obtain ⟨V, hp, hv, e, he, he'⟩ := hE y
    refine ⟨U ∩ V, ho.inter hp, ⟨hu, hv⟩, d + e, hd.add he, ?_⟩
    intro f hf
    have hi := hd.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      f.continuous f.hasCompactSupport
    have hj := he.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      f.continuous f.hasCompactSupport
    simp only [smul_eq_mul] at hi hj
    rw [LinearMap.add_apply, hd' f (hf.trans Set.inter_subset_left),
      he' f (hf.trans Set.inter_subset_right), ← integral_add hi hj]
    simp only [Pi.add_apply, mul_add]
  smul_mem' c D hD y := by
    obtain ⟨U, ho, hu, d, hd, hd'⟩ := hD y
    refine ⟨U, ho, hu, c • d, hd.smul c, ?_⟩
    intro f hf
    rw [LinearMap.smul_apply, hd' f hf, smul_eq_mul, ← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm c]

end Tests

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : Type} [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
  [MeasurableSpace Y] [BorelSpace Y] (dY : AdditiveHaarMeasure Y)

omit [BorelSpace Y] in
/-- On the zero space one can use a constant density. -/
theorem zero_dim [Subsingleton Y] (D : Distribution Y) : DensityAt dY.measure D 0 := by
  have : CompactSpace Y := ⟨Set.finite_univ.isCompact⟩
  let f₀ : SchwartzBruhat Y :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  let m := (dY.measure.real Set.univ : ℂ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_pos.ne')
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => D f₀ / m, integrable_const _, ?_⟩
  intro f _
  have he (x : Y) : f x = f 0 := congrArg (f : Y → ℂ) (Subsingleton.elim x 0)
  have hf : f = f 0 • f₀ := by
    ext x
    change f x = f 0 * 1
    rw [he, mul_one]
  conv_lhs => rw [hf, map_smul, smul_eq_mul]
  simp_rw [he]
  rw [integral_const, Complex.real_smul]
  change _ = m * _
  rw [mul_left_comm m, mul_div_cancel₀ _ hm]

/-- Transfer a local density from a distribution agreeing near zero with a
dilate of `D` back to `D`. -/
theorem transfer (s : Fˣ) (D E : Distribution Y) (h : DensityAt dY.measure E 0)
    (U : Set Y) (ho : IsOpen U) (hu : 0 ∈ U)
    (he : ∀ f : SchwartzBruhat Y, Function.support f ⊆ U → E f = D (scalarDilation s f)) :
    DensityAt dY.measure D 0 := by
  obtain ⟨V, hp, hv, d, hd, hE⟩ := h
  let e : Y ≃ₜ Y := Homeomorph.smul s
  let δ := distribHaarChar F s ^ Module.finrank F Y
  have hd' : Integrable (fun y : Y => d (s⁻¹ • y)) dY.measure := by
    change Integrable (d ∘ (Homeomorph.smul (α := Y) s⁻¹)) dY.measure
    rw [← (Homeomorph.smul (α := Y) s⁻¹).measurableEmbedding.integrable_map_iff, map_smul_addHaar]
    exact hd.smul_measure_nnreal
  refine ⟨e.symm ⁻¹' (U ∩ V), (ho.inter hp).preimage e.symm.continuous,
    show s⁻¹ • (0 : Y) ∈ U ∩ V by rw [smul_zero]; exact ⟨hu, hv⟩,
    fun y => δ⁻¹ • d (s⁻¹ • y), hd'.smul _, ?_⟩
  intro f hf
  let b := scalarDilation s⁻¹ f
  have hb : Function.support b ⊆ U ∩ V := by
    intro y hy
    have hy' : s • y ∈ Function.support f := by
      simpa only [Function.mem_support, b, scalarDilation_apply, inv_inv] using hy
    have : s⁻¹ • (s • y) ∈ U ∩ V := hf hy'
    rwa [inv_smul_smul] at this
  have hcancel : scalarDilation s b = f := by
    ext y
    unfold b
    rw [scalarDilation_apply, scalarDilation_apply, inv_inv, smul_inv_smul]
  calc
    D f = E b := by rw [he b (hb.trans Set.inter_subset_left), hcancel]
    _ = ∫ y, b y * d y ∂dY.measure := hE b (hb.trans Set.inter_subset_right)
    _ = ∫ y, f y * d (s⁻¹ • y) ∂dY.measure.map e := by
      rw [e.measurableEmbedding.integral_map]
      apply integral_congr_ae
      filter_upwards with y
      change scalarDilation s⁻¹ f y * d y = f (s • y) * d (s⁻¹ • (s • y))
      rw [scalarDilation_apply, inv_inv, inv_smul_smul]
    _ = _ := by
      rw [show dY.measure.map e = δ⁻¹ • dY.measure from map_smul_addHaar dY s,
        integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul]
      simp only [NNReal.smul_def, mul_smul_comm]

end Langlands.Endoscopy.LieTrace.ConicGerm
