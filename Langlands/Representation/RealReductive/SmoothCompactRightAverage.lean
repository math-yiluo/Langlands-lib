import Langlands.Analysis.L2BochnerRepresentative
import Langlands.Representation.RealReductive.SmoothCentralBitranslation
import Langlands.Representation.RealReductive.SmoothScalarCompactIntegral
import Langlands.Representation.Unitary.CompactIsotypicCompleteness

/-! # Smooth central equations and right averages in the regular Hilbert space -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory
open Langlands.Analysis
open scoped ContDiff Manifold

universe u v x

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance smoothRightAverageNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance smoothRightAverageNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance smoothRightAverageExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance smoothRightAverageLieGroup : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping

variable {X : Type x} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] (a : C(X, ℂ)) (j : C(X, G))

private theorem contMDiff_rightFamily (f : S) :
    ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ (fun p : G × G => (f : G → ℂ) (p.1 * p.2)) :=
  f.property.comp (contMDiff_mul I ∞)

/-- Average the right translates of a smooth scalar function against a continuous
weight over a compact parameter space. -/
def smoothScalarRightAverage (f : S) : S :=
  R.smoothScalarCompactIntegral ν a j (fun p : G × G => (f : G → ℂ) (p.1 * p.2))
    (R.contMDiff_rightFamily f)

@[simp]
theorem smoothScalarRightAverage_apply (f : S) (g : G) :
    (R.smoothScalarRightAverage ν a j f : G → ℂ) g =
      ∫ s, a s • (f : G → ℂ) (g * j s) ∂ν := rfl

/-- The average preserves the homogeneous central equations of its input. -/
theorem smoothScalarRightAverage_center_eq_zero (hR : R.IsInnerType)
    {z : R.envelopingCenter} {f : S} (hz : D z.val f = 0) :
    D z.val (R.smoothScalarRightAverage ν a j f) = 0 := by
  apply Subtype.ext
  funext g
  unfold smoothScalarRightAverage
  rw [R.smoothScalarCompactIntegral_enveloping ν a j]
  have hs (s : X) :
      R.smoothScalarFamilySection (fun p : G × G => (f : G → ℂ) (p.1 * p.2))
        (R.contMDiff_rightFamily f) (j s) = R.smoothScalarBiTranslate 1 (j s) f := by
    apply Subtype.ext
    funext g'
    simp [smoothScalarFamilySection]
  simp only [hs, R.smoothCentralBitranslation hR, hz, map_zero, Submodule.coe_zero,
    Pi.zero_apply, smul_zero, integral_zero]

variable [MeasurableSpace G] [BorelSpace G] [R1Space G]
  (μ : Measure G) [SigmaFinite μ] [μ.IsMulRightInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- On a smooth \(L^2\) input, the pointwise compact right average represents
the Bochner average of the right regular orbit. -/
def SmoothCompactRightAverageStatement : Prop :=
  have := ‹R1Space G›;
  have := ‹SigmaFinite μ›;
  have := ‹IsLocallyFiniteMeasure μ›;
  have := ‹μ.InnerRegularCompactLTTop›;
  ∀ (f : S) (hf : MemLp (f : G → ℂ) 2 μ),
    ∃ hp : MemLp (R.smoothScalarRightAverage ν a j f : G → ℂ) 2 μ,
      hp.toLp _ = ∫ s, a s • compactRightRegular μ (j s) (hf.toLp f) ∂ν

theorem smoothCompactRightAverage : SmoothCompactRightAverageStatement R ν a j μ := by
  intro f hf
  let := R.secondCountableTopology
  let f₂ : Lp ℂ 2 μ := hf.toLp (f : G → ℂ)
  let A (s : X) := a s • compactRightRegular μ (j s) f₂
  let F (p : X × G) := a p.1 • (f : G → ℂ) (p.2 * j p.1)
  have hA : Integrable A ν :=
    (a.continuous.smul ((continuous_compactRightRegular_apply μ f₂).comp j.continuous))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : AEStronglyMeasurable F (ν.prod μ) :=
    ((a.continuous.comp continuous_fst).smul (f.property.continuous.comp
      (continuous_snd.mul (j.continuous.comp continuous_fst)))).aestronglyMeasurable
  have hrep (s : X) : (A s : G → ℂ) =ᵐ[μ] fun g => F (s, g) := by
    have hmp := measurePreserving_mul_right μ (j s)
    have htranslate := Lp.coeFn_compMeasurePreserving f₂ hmp
    have hfun := hmp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
    filter_upwards [Lp.coeFn_smul (a s) (compactRightRegular μ (j s) f₂),
      htranslate, hfun] with g hsmul htr hfun
    have htr' : compactRightRegular μ (j s) f₂ g = f₂ (g * j s) := htr
    exact hsmul.trans (congrArg (fun z : ℂ => a s • z) (htr'.trans hfun))
  have havg : ((∫ s, A s ∂ν : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ]
      (R.smoothScalarRightAverage ν a j f : G → ℂ) :=
    coeFn_integral_l2_ae_eq hA hF (Eventually.of_forall hrep)
  let hp := (Lp.memLp (∫ s, A s ∂ν)).ae_eq havg
  exact ⟨hp, Lp.ext (hp.coeFn_toLp.trans havg.symm)⟩

end Langlands.RealReductive.RealReductiveGroup
