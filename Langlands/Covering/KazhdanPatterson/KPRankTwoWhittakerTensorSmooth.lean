import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerArchimedeanLift
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionQInvariance
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth

/-! # Smooth complex slices of the rank-two Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Global Langlands.Covering.GenuineAutomorphic
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "Place" => NumberField.InfinitePlace K
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "E[" w "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2
open _root_.MeasureTheory Langlands.Archimedean
open scoped ContDiff Manifold Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The pullback of a smooth complex section along a translated evaluation
homomorphism is smooth in mixed archimedean coordinates. -/
theorem smoothFunctions_kpRankTwoComplexEval (w : Place) (g : G) {f : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ 2) 𝓘(ℝ, ℂ) ∞ f) :
    (fun x => f (g * kpRankTwoComplexEval w x)) ∈ ArchimedeanGL.smoothFunctions K 2 := by
  let : CompleteSpace (ArchimedeanMatrix K 2) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  have : LocallyCompactSpace (ArchimedeanMatrix K 2) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let ev := (kpRankTwoComplexEval w).comp (archimedeanGLCoordinates K 2).symm.toMulEquiv.toMonoidHom
  have hev : Continuous ev :=
    (continuous_kpRankTwoComplexEval w).comp (archimedeanGLCoordinates K 2).symm.continuous
  let : MeasurableSpace (ArchimedeanGL K 2) := borel _
  have : BorelSpace (ArchimedeanGL K 2) := ⟨rfl⟩
  have : LocallyCompactSpace (ArchimedeanGL K 2) :=
    (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  have hs := LinearLieGroup.finiteDimensionalUnitHomSmooth (ArchimedeanMatrix K 2)
    (ArchimedeanGL K 2) (Matrix (Fin 2) (Fin 2) ℂ) Measure.haar ev hev
  exact hf.comp (contMDiff_const.mul hs : ContMDiff _ (matrixModel ℂ 2) ∞ fun y => g * ev y)

omit [IsTotallyComplex K] in
set_option backward.isDefEq.respectTransparency false in
private theorem smoothFunctions_placeProduct (h : Place → InfiniteAdelicGL K 2 → ℂ)
    (hh : ∀ w, h w ∈ ArchimedeanGL.smoothFunctions K 2) (s : Finset Place) :
    (fun x => ∏ w ∈ s, h w x) ∈ ArchimedeanGL.smoothFunctions K 2 := by
  let : CompleteSpace (ArchimedeanMatrix K 2) :=
    inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, ℂ) ∞
    (fun y : ArchimedeanGL K 2 => ∏ w ∈ s, h w ((archimedeanGLCoordinates K 2).symm y))
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert w s hw ih =>
    simp only [Finset.prod_insert hw]
    have he : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K 2) 𝓘(ℝ, ℂ) ∞
        (fun y : ArchimedeanGL K 2 => h w ((archimedeanGLCoordinates K 2).symm y)) := hh w
    exact ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff).comp
      (he.prodMk_space ih)

variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

local notation "p" => kpNumberFieldAdelicProjection D

include hj in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Smoothness in the archimedean directions follows from smoothness on the
complex groups. No smoothness assumption on the finite functions is needed. -/
theorem isArchimedeanSmooth_kpRankTwoWhittakerTensor
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (ε : rootsOfUnity n K →* ℂˣ) (F : ∀ v, (D.localCocycle v).Extension → ℂ)
    (f : Place → G → ℂ) (hf : ∀ w, ContMDiff (matrixModel ℂ 2) 𝓘(ℝ, ℂ) ∞ (f w))
    (hP : D.IsGenuineLocalFactors ε (kpRankTwoWhittakerProductFactors D j ε F f)) :
    letI := D.adelicTopology
    IsArchimedeanSmooth p (D.restrictedTensor (kpRankTwoWhittakerProductFactors D j ε F f)) := by
  let := D.adelicTopology
  intro e
  obtain ⟨ξ, rfl⟩ := D.coverMap_surjective e
  let h (w : Place) (x : InfiniteAdelicGL K 2) := kpGenuineExtension _ (j w) E[w] ε
    (f w) (ξ (.inr w) * j w (kpRankTwoComplexEval w x))
  have hh (w : Place) : h w ∈ ArchimedeanGL.smoothFunctions K 2 := by
    have he : h w = fun x => kpGenuineExtension _ (j w) E[w] ε
        (fun y => f w (y * kpRankTwoComplexEval w x)) (ξ (.inr w)) :=
      funext fun _ => kpGenuineExtension_mul_splitting ε (hj w).2 _ _ _
    rw [he]
    unfold kpGenuineExtension
    exact (ArchimedeanGL.smoothFunctions K 2).smul_mem _ (smoothFunctions_kpRankTwoComplexEval w _ (hf w))
  let c := ∏ᶠ v : Global.FinitePlace K, F (.inl v) (ξ (.inl v))
  refine ⟨⟨fun x => c * ∏ w, h w x, (ArchimedeanGL.smoothFunctions K 2).smul_mem c
    (smoothFunctions_placeProduct h hh Finset.univ)⟩, ?_⟩
  filter_upwards [eventually_eq_coverMap_kpRankTwoComplexLiftFamily D hj hOpen hπ] with y hy
  intro x hx
  rw [hy x hx, ← map_mul, hP.restrictedTensor_coverMap,
    KPRankTwoGaussExpansion.finprod_sum_type _ (hP.hasFiniteMulSupport _),
    ← finprod_eq_prod_of_fintype (fun w : Place => h w x)]
  simp only [RestrictedProduct.mul_apply, kpComplexLiftFamily_inl, mul_one, kpComplexLiftFamily_inr]
  rfl

end Langlands.KazhdanPatterson
