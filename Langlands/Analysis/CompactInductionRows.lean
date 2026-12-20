import Langlands.Representation.Unitary.IntegratedOperator
import Langlands.Analysis.ContinuousOperatorKernel
import Mathlib.MeasureTheory.Group.Measure

/-! # Rows of integrated operators in a compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Filter
open scoped NNReal

namespace Langlands.Analysis

variable {G X P F H : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace P]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Compact and parabolic coordinates for integration on the group. The
parameter space may include redundant coordinates. -/
structure CompactInductionCoordinates (μ : Measure G) (ν : Measure X) (η : Measure P) where
  k : X → G
  j : X × P → G
  haar : MeasurePreserving j (ν.prod η) μ

namespace CompactInductionCoordinates

variable {μ : Measure G} {ν : Measure X} {η : Measure P} (C : CompactInductionCoordinates μ ν η)
  (ω : P → F →L[ℂ] F)

/-- The action of a single kernel entry on a fibre vector. -/
def row (f : G → ℂ) (x y : X) (w : F) : F :=
  ∫ p, f ((C.k x)⁻¹ * C.j (y,p)) • ω p w ∂η

section InverseMap

variable [MeasurableInv G] [μ.IsInvInvariant] [SFinite ν] [SFinite η]
  (k : X → G) (j : P × X → G) (hj : Measurable j) (c : ℝ≥0)
  (h : μ = c • Measure.map j (η.prod ν))

/-- Invert a compact-times-parabolic decomposition to place the compact
factor on the right. Absorb the normalization in the parabolic measure. -/
def ofInverseMap : CompactInductionCoordinates μ ν (c • η) where
  k x := (k x)⁻¹
  j z := (j z.swap)⁻¹
  haar := by
    have hm : MeasurePreserving j ((c • η).prod ν) μ := by
      refine ⟨hj,?_⟩
      rw [Measure.prod_smul_left,Measure.map_smul _ hj.aemeasurable,← h]
    exact (Measure.measurePreserving_inv μ).comp (hm.comp Measure.measurePreserving_swap)

theorem row_ofInverseMap (f : G → ℂ) (x y : X) (w : F) :
    (ofInverseMap k j hj c h).row ω f x y w =
      c • ∫ p, f (k x * (j (p,y))⁻¹) • ω p w ∂η := by
  simp only [row,ofInverseMap,inv_inv,Prod.swap_prod_mk,integral_smul_nnreal_measure]

end InverseMap

variable [MeasurableMul G] [μ.IsMulLeftInvariant] [SFinite η] [CompleteSpace F]
  [TopologicalSpace X] [CompactSpace X]

/-- The continuous representative of the orbit in the compact picture
transforms by the normalized inducing action in parabolic coordinates. -/
def Covariant (φ : G → C(X,F)) (v : X → F) : Prop :=
  ∀ x, ∀ᵐ y ∂ν, ∀ᵐ p ∂η, φ ((C.k x)⁻¹ * C.j (y,p)) x = ω p (v y)

/-- Pullback of the vector-valued integral uses left invariance and Fubini,
without injectivity of the chosen coordinates. -/
theorem integral_row [SFinite ν] {φ : G → C(X,F)} {v : X → F} (hφ : C.Covariant ω φ v)
    (f : G → ℂ) (hf : Integrable (fun g => f g • φ g) μ) (x : X) :
    (∫ g, f g • φ g ∂μ) x = ∫ y, C.row ω f x y (v y) ∂ν := by
  let a := fun g => f g • φ g x
  let u := fun z => (C.k x)⁻¹ * C.j z
  have hu : MeasurePreserving u (ν.prod η) μ := C.haar.mul_left μ _
  have ha : Integrable a μ := (ContinuousMap.evalCLM ℂ x).integrable_comp hf
  have hm : AEStronglyMeasurable a (Measure.map u (ν.prod η)) := by
    rw [hu.map_eq]
    exact ha.aestronglyMeasurable
  rw [ContinuousMap.integral_apply hf]
  change (∫ g, a g ∂μ) = _
  calc
    _ = ∫ z, a (u z) ∂ν.prod η := by
      simpa only [hu.map_eq] using integral_map hu.measurable.aemeasurable hm
    _ = ∫ y, ∫ p, a (u (y,p)) ∂η ∂ν :=
      integral_prod _ (hu.integrable_comp_of_integrable ha)
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ x] with y hy
      refine integral_congr_ae ?_
      filter_upwards [hy] with p hp
      exact congrArg (fun w => f (u (y,p)) • w) hp

variable [BorelSpace X] [SecondCountableTopologyEither X F] [IsFiniteMeasure ν] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (hn : ∀ g z, ‖π g z‖ = ‖z‖)
  (hm : ∀ z, AEStronglyMeasurable (fun g => π g z) μ) (J : H →L[ℂ] Lp F 2 ν)

/-- Vector integration in the representation gives the row formula in the
compact model, with equality almost everywhere for each such vector. -/
theorem integrated_row (z : H) (v : X → F) (φ : G → C(X,F))
    (hj : ∀ g, J (π g z) = ContinuousMap.toLp 2 ν ℂ (φ g))
    (hφ : C.Covariant ω φ v) (f : G → ℂ) (hf : Integrable f μ)
    (hi : Integrable (fun g => f g • φ g) μ) :
    ∀ᵐ x ∂ν, J (integratedIsometricAction μ π hn hm f hf z) x =
      ∫ y, C.row ω f x y (v y) ∂ν := by
  let T := ContinuousMap.toLp 2 ν ℂ (E := F)
  have he : J (integratedIsometricAction μ π hn hm f hf z) = T (∫ g, f g • φ g ∂μ) := by
    rw [integratedIsometricAction_apply,← J.integral_comp_comm
      (isometricActionIntegrand_integrable μ π hn hm f hf z),← T.integral_comp_comm hi]
    exact integral_congr_ae (Eventually.of_forall fun g => by simp only [map_smul,hj,T])
  rw [he]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℂ)
    (∫ g, f g • φ g ∂μ)] with x hx
  exact hx.trans (C.integral_row ω hφ f hi x)

/-- For a continuous orbit in the uniform norm the extra integrability
condition is automatic on continuous compactly supported tests. -/
theorem integrated_row_of_continuous [TopologicalSpace G] [BorelSpace G]
    [IsFiniteMeasureOnCompacts μ] (z : H) (v : X → F) (φ : G → C(X,F)) (hc : Continuous φ)
    (hj : ∀ g, J (π g z) = ContinuousMap.toLp 2 ν ℂ (φ g)) (hφ : C.Covariant ω φ v)
    (f : G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∀ᵐ x ∂ν, J (integratedIsometricAction μ π hn hm f (hf.integrable_of_hasCompactSupport hs) z) x =
      ∫ y, C.row ω f x y (v y) ∂ν :=
  C.integrated_row ω π hn hm J z v φ hj hφ f _
    ((hf.smul hc).integrable_of_hasCompactSupport hs.smul_right)

end CompactInductionCoordinates
end Langlands.Analysis
