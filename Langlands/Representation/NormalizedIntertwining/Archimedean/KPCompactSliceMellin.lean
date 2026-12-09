import Langlands.Covering.GenuineArchimedeanChartProduct
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactSliceMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPRealAngleMellin

/-! # Kazhdan–Patterson rank-one numerators on compact chart slices -/

open Filter MeasureTheory Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis (compactSlice)
open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open Langlands.TruncatedMellin (denominator)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

section Amplitudes

variable {X V : Type*}

/-- The amplitude obtained from a lifted rank-one chart and a variable right
translate of it. -/
def kpRankOneChartAmplitude (L : X → E) (B : V → E) (b : E) (φ : E → ℂ) (z : X × V) : ℂ :=
  φ (L z.1 * (B z.2 * b))

end Amplitudes

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
private theorem continuous_kpRankOneKernel_on_chart
    {𝕜 : Type} [RCLike 𝕜] (P : ArchimedeanPlaceModel K 𝕜)
    {V : Type*} [TopologicalSpace V] {i j : Fin r} (hij : i ≠ j)
    (hA : ∀ a : A, a ^ n = 1) (W b : E) {φ : E → ℂ}
    (hφ : letI := D.adelicTopology; Continuous φ)
    (B : letI := D.adelicTopology; C(V, E)) (ν : Fin r → ℂ) :
    Continuous (fun z : 𝕜 × V =>
      flatBorelFamily p φ ν (W * kpAdelicTransvectionLift D hij (P.rootAdele z.1) * (B z.2 * b))) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  have hF := continuous_flatBorelFamily_apply (kpNumberFieldAdelicProjection_continuous D hOpen hπ) hφ ν
  have hRoot := (continuous_kpAdelicTransvectionLift D hOpen hπ hA hij).comp
    (P.continuous_rootAdele.comp (continuous_fst : Continuous (Prod.fst : 𝕜 × V → 𝕜)))
  exact hF.comp ((continuous_const.mul hRoot).mul ((B.continuous.comp continuous_snd).mul_const b))

section RealPlace

variable (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsReal w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

include hOpen hπ in
/-- The real-place numerator takes values in the supremum norm on every compact
right chart slice over the standard compact subgroup. -/
theorem exists_kpRealRankOneNumerators_on_compactSlice
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ, E), (∀ θ, p (L θ) = realPlaceRankOne w e (angleCompact θ)) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
          {t k : Set V} [CompactSpace k], IsOpen t → k ⊆ t →
          ∀ {a : V → G∞} (B : C(V, E)), ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a t →
          (∀ y ∈ t, p (B y) = include∞ ((coords).symm (a y))) →
          ∀ (b : E), (∀ y : k, p (B y * b) ∈ standardCompact K r) → ∀ N : ℕ,
            let u := kpRealRankOneParameter w e β
            let F := kpRankOneChartAmplitude D L B b φ
            let G ν (z : ℝ × V) := kpRealRankOneKernel D w e W φ (B z.2 * b) ν z.1
            DifferentiableOn ℂ (fun ν => compactSliceAngleNumerator N k F (u ν))
                {ν | -((N + 1 : ℕ) : ℝ) < (u ν).re} ∧
              ∀ ν, 0 < (u ν).re →
                Integrable (compactSlice k (G ν)) ∧
                ∀ y : k, compactSliceAngleNumerator N k F (u ν) y =
                  denominator (N + 1) (u ν) • (∫ x, G ν (x, y)) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hAmp⟩ := exists_kpRealRankOneCotangentAmplitude D c w e hOpen hπ hA h01 U W hW χ β hβ
  refine ⟨L, hL, ?_⟩
  intro φ hφ hSmooth hLaw V _ _ t k _ ht hkt a B ha hB b hb N
  dsimp only
  refine compactSliceAngleNumerator_spec N ht hkt ?_ ?_ ?_ ?_ ?_
  · exact hφ.comp ((L.continuous.comp continuous_fst).mul
      ((B.continuous.comp continuous_snd).mul_const b))
  · unfold kpRankOneChartAmplitude
    simpa only [one_mul, mul_assoc] using
      hSmooth.contDiffOn_comp_archimedeanLift_mul isOpen_univ ht
        (contMDiff_realPlaceAngleCompact w e).contMDiffOn ha
        L.continuous.continuousOn B.continuous.continuousOn (fun θ _ => hL θ) hB 1 b
  · unfold kpRealRankOneParameter kpPlaceCorootExponent
    fun_prop
  · intro ν _
    exact continuous_kpRankOneKernel_on_chart D hOpen hπ P hij hA W b hφ B ν
  · intro ν _ y
    exact hAmp hLaw (hb y) ν

end RealPlace

section ComplexPlace

variable (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)

local notation "P" => ArchimedeanPlaceModel.ofIsComplex w.property
local notation "hij" => e.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1)

include hOpen hπ in
/-- The complex-place numerator takes values in the supremum norm on every
compact right chart slice over the standard compact subgroup. -/
theorem exists_kpComplexRankOneNumerators_on_compactSlice
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D P c (Ne.symm hij) x) : ℂ) =
      ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ L : C(ℝ × ℝ, E),
      (∀ x, p (L x) = include∞ ((coords).symm (complexPlaceSignedPolarCompact w e x))) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsArchimedeanSmooth p φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
          {t k : Set V} [CompactSpace k], IsOpen t → k ⊆ t →
          ∀ {a : V → G∞} (B : C(V, E)), ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ a t →
          (∀ y ∈ t, p (B y) = include∞ ((coords).symm (a y))) →
          ∀ (b : E), (∀ y : k, p (B y * b) ∈ standardCompact K r) → ∀ N : ℕ,
            let u := kpComplexRankOneParameter w e β
            let F := kpRankOneChartAmplitude D L B b φ
            let G ν (z : ℂ × V) := kpComplexRankOneKernel w e D W φ (B z.2 * b) ν z.1
            DifferentiableOn ℂ (fun ν => compactSlicePolarNumerator N k F (u ν))
                {ν | -((N + 1 : ℕ) : ℝ) < (2 * u ν).re} ∧
              ∀ ν, 0 < (u ν).re →
                Integrable (compactSlice k (G ν)) ∧
                ∀ y : k, compactSlicePolarNumerator N k F (u ν) y =
                  denominator (N + 1) (2 * u ν) • (∫ z, G ν (z, y)) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hAmp⟩ := exists_kpComplexRankOnePolarAmplitude w e D c hOpen hπ hA h01 U W hW χ β hβ
  refine ⟨L, hL, ?_⟩
  intro φ hφ hSmooth hLaw V _ _ t k _ ht hkt a B ha hB b hb N
  dsimp only
  refine compactSlicePolarNumerator_spec N ht hkt ?_ ?_ ?_ ?_ ?_
  · exact hφ.comp ((L.continuous.comp continuous_fst).mul
      ((B.continuous.comp continuous_snd).mul_const b))
  · unfold kpRankOneChartAmplitude
    have hs : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hsmooth := hSmooth.contDiffOn_comp_archimedeanLift_mul hs ht
      (contMDiffOn_complexPlaceSignedPolarCompact w e) ha
      L.continuous.continuousOn B.continuous.continuousOn (fun x _ => hL x) hB 1 b
    exact hsmooth.congr (fun z _ => by rw [one_mul, mul_assoc])
  · unfold kpComplexRankOneParameter kpPlaceCorootExponent
    fun_prop
  · intro ν _
    exact continuous_kpRankOneKernel_on_chart D hOpen hπ P hij hA W b hφ B ν
  · intro ν _ y
    exact hAmp hLaw (hb y) ν

end ComplexPlace

end Langlands.KazhdanPatterson
