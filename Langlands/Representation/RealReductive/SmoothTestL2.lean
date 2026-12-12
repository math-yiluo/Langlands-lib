import Langlands.Representation.RealReductive.CartanDecomposition
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Smooth test functions in `L²` -/

noncomputable section

open Filter Function Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

theorem memLp_smoothTest (f : R.smoothTestFunctions) : MemLp (f : G → ℂ) 2 μ :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

/-- The linear map assigning to a compactly supported smooth function its `L²` class. -/
def smoothTestToL2 : R.smoothTestFunctions →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (R.memLp_smoothTest μ f).toLp f
  map_add' f g := MemLp.toLp_add (R.memLp_smoothTest μ f) (R.memLp_smoothTest μ g)
  map_smul' c f := MemLp.toLp_const_smul c (R.memLp_smoothTest μ f)

theorem smoothTestToL2_ae_eq (f : R.smoothTestFunctions) :
    R.smoothTestToL2 μ f =ᵐ[μ] (f : G → ℂ) :=
  (R.memLp_smoothTest μ f).coeFn_toLp

theorem smoothTestToL2_injective [μ.IsOpenPosMeasure] :
    Injective (R.smoothTestToL2 μ) := by
  intro f g h
  apply Subtype.ext
  have hae : (f : G → ℂ) =ᵐ[μ] (g : G → ℂ) := by
    rw [← MemLp.toLp_eq_toLp_iff (R.memLp_smoothTest μ f) (R.memLp_smoothTest μ g)]
    exact h
  exact Measure.eq_of_ae_eq hae f.2.1.continuous g.2.1.continuous

private theorem exists_smoothTest_near_continuous [BorelSpace G] (f : G → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : R.smoothTestFunctions,
      dist ((hf.memLp_of_hasCompactSupport hfc : MemLp f 2 μ).toLp f)
        (R.smoothTestToL2 μ g) < δ := by
  let := R.t2Space
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let := R.secondCountableTopology
  let mass : ℝ≥0∞ := (μ (tsupport f)) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hmass : mass ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfc.measure_lt_top.ne
  let η : ℝ := δ / (mass.toReal + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨g, hg, hgs⟩ :=
    hf.exists_contMDiff_approx 𝓘(ℝ, R.lieAlgebra) ⊤ continuous_const (fun _ => hη)
  let gTest : R.smoothTestFunctions := ⟨g, g.contMDiff, hfc.mono hgs⟩
  refine ⟨gTest, ?_⟩
  have hs : support (f - (g : G → ℂ)) ⊆ tsupport f := by
    intro x hx
    by_contra hxf
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
    have hg0 : g x = 0 := notMem_support.mp fun hxg => hxf (subset_closure (hgs hxg))
    exact hx (by simp [hf0, hg0])
  have hcont : Continuous (f - (g : G → ℂ)) := hf.sub g.contMDiff.continuous
  have hnorm : eLpNorm (f - (g : G → ℂ)) 2 μ ≤ mass * ENNReal.ofReal η := by
    rw [← eLpNorm_restrict_eq_of_support_subset hcont.aestronglyMeasurable hs]
    have hbound : ∀ᵐ x ∂μ.restrict (tsupport f), ‖(f - (g : G → ℂ)) x‖ ≤ η :=
      Eventually.of_forall fun x => by
        rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
        exact (hg x).le
    simpa only [Measure.restrict_apply_univ, mass] using
      eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable hbound
  change dist ((hf.memLp_of_hasCompactSupport hfc : MemLp f 2 μ).toLp f)
    ((R.memLp_smoothTest μ gTest).toLp (g : G → ℂ)) < δ
  rw [Lp.dist_edist, Lp.edist_toLp_toLp]
  have hw := ENNReal.toReal_mono (ENNReal.mul_ne_top hmass ENNReal.ofReal_ne_top) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at hw
  apply hw.trans_lt
  have htotal : (mass.toReal + 1) * η = δ := by
    dsimp [η]
    rw [mul_div_cancel₀ _ (by positivity : mass.toReal + 1 ≠ 0)]
  rw [← htotal]
  exact mul_lt_mul_of_pos_right (lt_add_one _) hη

end FiniteOnCompacts

theorem denseRange_smoothTestToL2 [BorelSpace G] [μ.Regular] :
    DenseRange (R.smoothTestToL2 μ) := by
  let := R.t2Space
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let := R.secondCountableTopology
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨f, hfc, hdist, hf, hfm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hhalf).ne'
  obtain ⟨g, hg⟩ := R.exists_smoothTest_near_continuous μ f hf hfc hhalf
  refine ⟨R.smoothTestToL2 μ g, ⟨g, rfl⟩, ?_⟩
  have hu : dist u (hfm.toLp f) ≤ ε / 2 := by
    rw [← Lp.toLp_coeFn u (Lp.memLp u), Lp.dist_edist, Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
      (ENNReal.toReal_ofReal hhalf.le)
  exact (dist_triangle u (hfm.toLp f) _).trans_lt (by linarith)

end Langlands.RealReductive.RealReductiveGroup
