import Langlands.Global.FiberRiesz
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Transport on each level of a continuous disintegration -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported NNReal

namespace Langlands.Global.WeilSiegel

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {q : X → Y} {μ : Measure X} {ρ : Measure Y} {ν : Y → Measure X}

/-- The compactly supported real test density given by a continuous disintegration. -/
def HasContinuousFiberDensity.realDensity (hd : HasContinuousFiberDensity q μ ρ ν)
    (hq : Continuous q) (f : C_c(X, ℝ)) : C_c(Y, ℝ) where
  toFun y := ∫ x, f x ∂ν y
  continuous_toFun := by
    have hc := (hd.2 (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
      (f.hasCompactSupport.comp_left Complex.ofReal_zero)).1
    simp_rw [integral_complex_ofReal] at hc
    exact Complex.continuous_re.comp hc
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.isCompact.image hq)
    intro y hy
    by_contra h
    apply hy
    apply integral_eq_zero_of_ae
    filter_upwards [hd.1 y] with x hx
    by_contra hx'
    exact h ⟨x, subset_tsupport f hx', hx⟩

omit [BorelSpace X] [BorelSpace Y] in
theorem HasContinuousFiberDensity.isRealTestDensity (hd : HasContinuousFiberDensity q μ ρ ν)
    (hq : Continuous q) (f : C_c(X, ℝ)) : IsRealTestDensity q μ ρ f (hd.realDensity hq f) := by
  intro k hk
  have he := (hd.2 (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp f.continuous)
    (f.hasCompactSupport.comp_left Complex.ofReal_zero)).2 (fun y => (k y : ℂ))
      (Complex.continuous_ofReal.comp hk)
  simp_rw [integral_complex_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure] [∀ y, IsFiniteMeasureOnCompacts (ν y)]

/-- A level-preserving homeomorphism scales each fiber by the same factor as the source. -/
theorem HasContinuousFiberDensity.map_fiber (hd : HasContinuousFiberDensity q μ ρ ν)
    (hq : Continuous q) (T : X ≃ₜ X) (hT : ∀ x, q (T x) = q x)
    (c : ℝ≥0) (hm : μ.map T = c • μ) (y : Y) : (ν y).map T = c • ν y := by
  have := IsFiniteMeasureOnCompacts.map (ν y) T
  have he : MeasurableEmbedding T := T.isClosedEmbedding.measurableEmbedding
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C_c(X, ℝ) := ⟨⟨f ∘ T, f.continuous.comp T.continuous⟩,
    f.hasCompactSupport.comp_homeomorph T⟩
  have hg : IsRealTestDensity q μ ρ g ((c : ℝ) • hd.realDensity hq f) := by
    intro k hk
    change (∫ x, f (T x) * k (q x) ∂μ) = ∫ y, (c : ℝ) * hd.realDensity hq f y * k y ∂ρ
    simp only [mul_assoc, integral_const_mul, ← hd.isRealTestDensity hq f k hk]
    have heq := he.integral_map (μ := μ) (fun x => f x * k (q x))
    simp only [hm, integral_smul_nnreal_measure, hT] at heq
    exact heq.symm
  have h := (hd.isRealTestDensity hq g).unique hg
  rw [he.integral_map, integral_smul_nnreal_measure]
  exact DFunLike.congr_fun h y

variable [AddCommGroup X] [IsTopologicalAddGroup X] [μ.IsAddHaarMeasure]

/-- The support on any given level is stable under additive automorphisms preserving the level map. -/
theorem HasContinuousFiberDensity.mem_support (hd : HasContinuousFiberDensity q μ ρ ν)
    (hq : Continuous q) (T : X ≃ₜ+ X) (hT : ∀ x, q (T x) = q x)
    {x : X} {y : Y} (hx : x ∈ (ν y).support) : T x ∈ (ν y).support := by
  have : (μ.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map μ
  obtain ⟨c, hm⟩ : ∃ c : ℝ≥0, μ.map T = c • μ := ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have he : MeasurableEmbedding T := T.toHomeomorph.isClosedEmbedding.measurableEmbedding
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  have hp := (Measure.mem_support_iff_forall _).mp hx (T ⁻¹' U) (T.continuous.continuousAt hU)
  rw [← he.map_apply, show (ν y).map T = c • ν y from hd.map_fiber hq T.toHomeomorph hT c hm y,
    Measure.smul_apply] at hp
  by_contra! h
  rw [nonpos_iff_eq_zero.mp h, smul_zero] at hp
  exact lt_irrefl _ hp

end Langlands.Global.WeilSiegel
