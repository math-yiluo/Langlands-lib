import Langlands.Analysis.QuadraticComparison
import Langlands.Representation.RealReductive.CartanDescentSmooth
import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.SegmentExponentialChart

/-! # Quadratic integrals in invariant exponential coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

open private lieAlgebraTraceForm_nondegenerate lieAlgebraTraceForm_adjoint from
  Langlands.Representation.RealReductive.CartanWeylDenominator
open private contMDiff_comp_zeroRangeEquiv_symm zeroExpStructure zeroRangeEquiv from
  Langlands.Representation.RealReductive.Schwartz
open private mem_zeroGroupLieAlgebra_iff from Langlands.Representation.RealReductive.CartanWeylSubgroup

/-- The ambient quadratic phase on the Lie algebra. -/
def groupPhase : LinearMap.BilinForm ℝ R.lieAlgebra := -R.lieAlgebraTraceForm

theorem groupPhase_symm : R.groupPhase.IsSymm := by
  constructor
  intro x y
  exact congrArg Neg.neg (R.lieAlgebraTraceForm_symmetric x y)

theorem groupPhase_nondegenerate : R.groupPhase.Nondegenerate := by
  obtain ⟨hl,hr⟩ := lieAlgebraTraceForm_nondegenerate R
  exact ⟨fun X hX => hl X fun Y => neg_eq_zero.mp (hX Y),
    fun X hX => hr X fun Y => neg_eq_zero.mp (hX Y)⟩

theorem groupPhase_adjoint (g : G) (X Y : R.lieAlgebra) :
    R.groupPhase (R.adjoint g X) (R.adjoint g Y) = R.groupPhase X Y :=
  congrArg Neg.neg (lieAlgebraTraceForm_adjoint R g X Y)

variable (h₀ : R.zeroGroup = ⊤)

theorem contDiff_comp_fullExp {f : R.zeroGroup → ℂ} (hf : R.IsSmoothOnZeroGroup f) :
    ContDiff ℝ ∞ (fun X => f (R.fullExp h₀ X)) := by
  have hsub : R.lieAlgebra.toSubmodule ≤ R.zeroGroupLieAlgebra := by
    intro X hX
    apply (mem_zeroGroupLieAlgebra_iff R).mpr
    intro t
    exact ⟨R.fullExp h₀ (t • (⟨X,hX⟩ : R.lieAlgebra)), R.toUnits_exp _⟩
  let i := Submodule.inclusion hsub
  have he (X : R.lieAlgebra) : R.fullExp h₀ X = R.zeroGroupExp (i X) := by
    apply R.isClosedEmbedding_zeroGroupToUnits.injective
    apply Units.ext
    change R.descentVal _ = R.descentVal _
    rw [R.descentVal_fullExp, R.descentVal_zeroGroupExp]
    rfl
  simp_rw [he]
  let := (zeroExpStructure R).chartedSpace
  have hd : ContDiff ℝ ∞ (fun X => f (R.zeroGroupExp X)) :=
    ((contMDiff_comp_zeroRangeEquiv_symm R hf).comp (zeroExpStructure R).contMDiff_expG).contDiff
  exact hd.comp i.toContinuousLinearMap.contDiff

/-- The smooth factor and oscillatory phase, before localization. -/
def phaseFactor (W : R.lieAlgebra → ℂ) (s : ℝ) (X : R.lieAlgebra) : ℂ :=
  Complex.exp (Complex.I * ((R.groupPhase X X / s^2 : ℝ) : ℂ)) * W X

theorem continuous_phaseFactor {W : R.lieAlgebra → ℂ} (hW : Continuous W) (s : ℝ) :
    Continuous (R.phaseFactor W s) := by
  have hc : Continuous (fun X => R.groupPhase X X) :=
    (R.groupPhase.toContinuousBilinearMap.continuous.clm_apply continuous_id)
  unfold phaseFactor
  fun_prop

theorem phaseFactor_adjoint {W : R.lieAlgebra → ℂ} (hW : ∀ g X, W (R.adjoint g X) = W X)
    (s : ℝ) (g : G) (X : R.lieAlgebra) :
    R.phaseFactor W s (R.adjoint g X) = R.phaseFactor W s X := by
  rw [phaseFactor, R.groupPhase_adjoint, hW, phaseFactor]

/-- Pullback of a localized test function times the Haar density. -/
def segmentAmplitude (χ : A → ℝ) (W : R.lieAlgebra → ℂ) (j : R.lieAlgebra → ℝ)
    (f : R.zeroGroup → ℂ) : R.lieAlgebra → ℂ :=
  R.segmentSource.indicator fun X => (j X : ℂ) * (χ (NormedSpace.exp (X : A)) : ℂ) *
    W X * f (R.fullExp h₀ X)

variable {χ : A → ℝ} {W : R.lieAlgebra → ℂ} {j : R.lieAlgebra → ℝ} {f : R.zeroGroup → ℂ}

theorem segmentAmplitude_zero (hχ : χ 1 = 1) (hW : W 0 = 1) (hj : j 0 = 1) (f : R.zeroGroup → ℂ) :
    R.segmentAmplitude h₀ χ W j f 0 = f 1 := by
  have h : R.fullExp h₀ 0 = 1 := Subtype.ext R.exp_zero
  rw [segmentAmplitude, indicator_of_mem R.zero_mem_segmentSource, h, hj, hW]
  simp [hχ]

theorem segmentAmplitude_support (hχ : tsupport χ ⊆ segmentLogDomain A)
    (hf : HasCompactSupport f) (W : R.lieAlgebra → ℂ) (j : R.lieAlgebra → ℝ) :
    HasCompactSupport (R.segmentAmplitude h₀ χ W j f) ∧
      tsupport (R.segmentAmplitude h₀ χ W j f) ⊆ R.segmentSource := by
  let K := tsupport (R.segmentMultiplier h₀ χ W * f)
  have hK : IsCompact K := hf.mul_left
  have hsub : K ⊆ R.fullExp h₀ '' R.segmentSource := fun _ hx =>
    (R.tsupport_segmentMultiplier h₀ hχ W (tsupport_mul_subset_left (g := f) hx)).2
  have hc := hK.image_of_continuousOn ((R.continuousOn_segmentCoordinates h₀).mono hsub)
  have hs : tsupport (R.segmentAmplitude h₀ χ W j f) ⊆ R.segmentCoordinates '' K := by
    refine closure_minimal ?_ hc.isClosed
    intro X hX
    change R.segmentAmplitude h₀ χ W j f X ≠ 0 at hX
    have hx : X ∈ R.segmentSource := by
      by_contra hn
      exact hX (indicator_of_notMem hn _)
    refine ⟨R.fullExp h₀ X, subset_tsupport _ ?_, R.segmentCoordinates_fullExp h₀ hx⟩
    change R.segmentMultiplier h₀ χ W (R.fullExp h₀ X) * f (R.fullExp h₀ X) ≠ 0
    rw [R.segmentMultiplier_fullExp h₀ χ W hx]
    rw [segmentAmplitude, indicator_of_mem hx, mul_assoc (j X : ℂ), mul_assoc (j X : ℂ)] at hX
    exact right_ne_zero_of_mul hX
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨X,hX,rfl⟩ := hsub hg
  rwa [R.segmentCoordinates_fullExp h₀ hX]

theorem contDiff_segmentAmplitude (hχ : tsupport χ ⊆ segmentLogDomain A)
    (hc : ContDiff ℝ ∞ χ) (hW : ContDiff ℝ ∞ W) (hj : ContDiffOn ℝ ∞ j R.segmentSource)
    (hf : HasCompactSupport f) (hs : R.IsSmoothOnZeroGroup f) :
    ContDiff ℝ ∞ (R.segmentAmplitude h₀ χ W j f) := by
  have he : ContDiff ℝ ∞ (fun X : R.lieAlgebra => NormedSpace.exp (X : A)) := by
    have ha : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    exact ha.comp R.lieAlgebra.toSubmodule.subtypeL.contDiff
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X ∈ tsupport (R.segmentAmplitude h₀ χ W j f)
  · have hn := R.isOpen_segmentSource.mem_nhds ((R.segmentAmplitude_support h₀ hχ hf W j).2 hx)
    have hd : ContDiffAt ℝ ∞ (fun Y => (j Y : ℂ) * (χ (NormedSpace.exp (Y : A)) : ℂ) *
        W Y * f (R.fullExp h₀ Y)) X := by
      have hdj := hj.contDiffAt hn
      have hce := hc.comp he
      have hfe := R.contDiff_comp_fullExp h₀ hs
      exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp X hdj).mul
        (Complex.ofRealCLM.contDiff.comp hce).contDiffAt).mul hW.contDiffAt).mul hfe.contDiffAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hn] with Y hY
    rw [segmentAmplitude, indicator_of_mem hY]
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem quadraticIntegral_segmentAmplitude [MeasurableSpace R.lieAlgebra] [BorelSpace R.lieAlgebra]
    {μ : Measure R.zeroGroup} {σ : Measure R.lieAlgebra}
    (ho : IsOpen (R.fullExp h₀ '' R.segmentSource))
    (hint : ∀ φ : R.zeroGroup → ℂ, Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ R.fullExp h₀ '' R.segmentSource →
      (∫ g, φ g ∂μ) = ∫ X in R.segmentSource, (j X : ℂ) * φ (R.fullExp h₀ X) ∂σ)
    (hχ : tsupport χ ⊆ segmentLogDomain A) (hc : Continuous χ) (hW : Continuous W)
    (hf : HasCompactSupport f) (hs : Continuous f) (s : ℝ) :
    quadraticIntegral σ R.groupPhase (R.segmentAmplitude h₀ χ W j f) s =
      ∫ g, R.segmentMultiplier h₀ χ (R.phaseFactor W s) g * f g ∂μ := by
  have hM := R.continuous_segmentMultiplier h₀ ho hχ hc (R.continuous_phaseFactor hW s)
  rw [hint (fun g => R.segmentMultiplier h₀ χ (R.phaseFactor W s) g * f g) (hM.mul hs) hf.mul_left (fun _ hx =>
    (R.tsupport_segmentMultiplier h₀ hχ _ (tsupport_mul_subset_left (g := f) hx)).2),
    ← integral_indicator R.isOpen_segmentSource.measurableSet, quadraticIntegral]
  apply integral_congr_ae
  filter_upwards with X
  by_cases hx : X ∈ R.segmentSource
  · rw [indicator_of_mem hx, R.segmentMultiplier_fullExp h₀ χ _ hx,
      segmentAmplitude, indicator_of_mem hx, phaseFactor]
    ring
  · rw [indicator_of_notMem hx, segmentAmplitude, indicator_of_notMem hx, mul_zero]

end Langlands.RealReductive.RealReductiveGroup
