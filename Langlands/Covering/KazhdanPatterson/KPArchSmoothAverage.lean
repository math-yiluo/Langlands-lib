import Langlands.Covering.KazhdanPatterson.KPArchBiPairing
import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Global.ArchimedeanSmoothDifferential

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary

section Compact
variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ρ : Measure X) [IsFiniteMeasure ρ]
local notation "G" => InfiniteAdelicGL F n
local notation "A" => ArchimedeanGL F n
local notation "M" => ArchimedeanMatrix F n
local notation "e" => archimedeanGLCoordinates F n

private theorem smooth_average {a b : X → G} (ha : Continuous a) (hb : Continuous b)
    (f : SmoothCompactKernel F n) :
    (fun g => ∫ k, f.val.val (a k * g * b k) ∂ρ) ∈ smoothFunctions F n := by
  let S := range (Units.val : A → M)
  have hs : IsOpen S := Units.isOpenEmbedding_val.isOpen_range
  let L : X → M →L[ℝ] M := fun k => ((ContinuousLinearMap.mul ℝ M).flip (e (b k)).val).comp
    (ContinuousLinearMap.mul ℝ M (e (a k)).val)
  have hl : Continuous L :=
    ((ContinuousLinearMap.mul ℝ M).flip.continuous.comp
      (Units.continuous_val.comp ((e).continuous.comp hb))).clm_comp
    ((ContinuousLinearMap.mul ℝ M).continuous.comp (Units.continuous_val.comp ((e).continuous.comp ha)))
  have hv (k : X) (x : A) : L k x.val = (e (a k) * x * e (b k)).val := rfl
  have hm : ∀ k ∈ (univ : Set X), ∀ x ∈ S, L k x ∈ S := by
    rintro k _ _ ⟨x, rfl⟩
    exact ⟨_, (hv k x).symm⟩
  have h := (Langlands.Analysis.compactLinearParameterIntegral X M M ρ univ isCompact_univ
    S hs S hs (fun _ => 1) continuous_const L hl (coordinateExtension F n f.val)
    (coordinateExtension_contDiffOn F n f.val) hm).1
  have hc := h.contMDiffOn.comp_contMDiff (Units.contMDiff_val (n := ∞)) (fun g => ⟨g, rfl⟩)
  change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞
    (fun g : A => ∫ k, f.val.val (a k * (e).symm g * b k) ∂ρ)
  simpa only [comp_def, setIntegral_univ, one_mul, hv, coordinateExtension_apply,
    map_mul, ContinuousMulEquiv.symm_apply_apply] using hc

private theorem regularSpace (B : Type*) [TopologicalSpace B] [T2Space B] : R1Space B := inferInstance

/-- Average simultaneous left and right translates of a test over a compact parameter. -/
def translatedAverage {a b : X → G} (ha : Continuous a) (hb : Continuous b)
    (f : SmoothCompactKernel F n) : SmoothCompactKernel F n := by
  refine ⟨⟨_, smooth_average ρ ha hb f⟩, ?_⟩
  have : R1Space G := regularSpace G
  apply HasCompactSupport.of_support_subset_isCompact
    (((isCompact_range ha).inv.mul f.property.isCompact).mul (isCompact_range hb).inv)
  intro g hg
  by_contra hn
  apply hg
  refine integral_eq_zero_of_ae (ae_of_all _ ?_)
  intro k
  by_contra h
  exact hn ⟨_, ⟨_, inv_mem_inv.mpr (mem_range_self k), _, subset_tsupport _ h, rfl⟩,
    _, inv_mem_inv.mpr (mem_range_self k), by simp [mul_assoc]⟩

end Compact

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
local notation "Test" => SmoothCompactKernel K 2
local notation "G" => InfiniteAdelicGL K 2

/-- The selected compact bi-average as a smooth compact test. -/
def biTest (f : Test) : Test :=
  translatedAverage (unitaryLaw P) (continuous_const (y := 1)) (continuous_compact P)
    (translatedAverage (unitaryLaw P) (continuous_compact P).inv (continuous_const (y := 1)) f)

theorem biTest_apply (f : Test) (g : G) : (biTest P f).val.val g = biAverage P f g := by
  simp only [biTest, translatedAverage, Pi.inv_apply, one_mul, mul_one, biAverage, leftAverage]

end Langlands.KazhdanPatterson.KPArchRadial
