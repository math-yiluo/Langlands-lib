import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPolarAngleLift
import Langlands.Representation.NormalizedIntertwining.Archimedean.KPRealAngleMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations

/-! # Weighted compact charts for Kazhdan–Patterson roots -/

noncomputable section

open Filter MeasureTheory NumberField Set
open scoped Classical Real

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

/-- Convert the complex root coordinate to the signed polar angle chart. -/
def polarMellinAngleCoordinates (z : ℂ) : ℝ × ℝ :=
  (Real.arcsin (radialParameter ‖z‖), Complex.arg z)

theorem measurable_polarMellinAngleCoordinates : Measurable polarMellinAngleCoordinates := by
  have h : Continuous (fun x : ℝ × ℝ => (Real.arcsin x.1, x.2)) :=
    (Real.continuous_arcsin.comp continuous_fst).prodMk continuous_snd
  change Measurable ((fun x : ℝ × ℝ => (Real.arcsin x.1, x.2)) ∘ polarMellinCoordinates)
  exact h.measurable.comp measurable_polarMellinCoordinates

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean (complexGLTwoWeyl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (standardCompact)
open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- In the original complex root coordinate, the polar amplitude formula
extends to the origin and the principal argument endpoint for a continuous kernel. -/
private theorem HasPolarAmplitude.eq_weight_smul
    {f : ℂ → ℂ} {B : ℝ × ℝ → ℂ} {u : ℂ} (h : HasPolarAmplitude f B u)
    (hf : Continuous f) (hB : Continuous B) (z : ℂ) :
    f z = polarMellinWeight u z • B (polarMellinCoordinates z) := by
  let g (x : ℝ × ℝ) : ℂ :=
    ((1 + x.1 ^ 2 : ℝ) : ℂ) ^ (-u - 1) • B (radialParameter x.1, x.2)
  have hsymm : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have he : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun x => (x.1 : ℂ) * (Real.cos x.2 + Real.sin x.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [he]
    fun_prop
  have hr : Continuous (fun x : ℝ × ℝ => radialParameter x.1) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))).inv₀
      (fun x => (Real.sqrt_pos.2 (by positivity : 0 < 1 + x.1 ^ 2)).ne')
  have hw : Continuous (fun x : ℝ × ℝ => ((1 + x.1 ^ 2 : ℝ) : ℂ) ^ (-u - 1)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_fst.pow 2))).cpow
      continuous_const (fun x =>
        Complex.ofReal_mem_slitPlane.mpr (by positivity : 0 < 1 + x.1 ^ 2))
  have he : EqOn (f ∘ Complex.polarCoord.symm) g (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :=
    fun x hx => h x.1 hx.1 x.2 hx.2
  have hc := he.closure (hf.comp hsymm) (hw.smul (hB.comp (hr.prodMk continuous_snd)))
  rw [closure_prod_eq, closure_Ioi, closure_Ioo (by linarith [Real.pi_pos])] at hc
  have hz : (‖z‖, Complex.arg z) ∈ Ici (0 : ℝ) ×ˢ Icc (-π) π :=
    ⟨norm_nonneg _, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hs : Complex.polarCoord.symm (‖z‖, Complex.arg z) = z := by
    rw [Complex.polarCoord_symm_apply]
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I z
  simpa only [Function.comp_apply, hs, g, polarMellinWeight, polarMellinCoordinates]
    using hc hz

variable {K : Type*} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "hM" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "coords" => archimedeanGLCoordinates K r
local notation "include∞" => AdelicGL.ofInfinite K r

include hOpen hπ in
/-- The real-place root kernel is a scalar cotangent weight times evaluation
in a lifted compact angle chart. -/
theorem exists_kpRealRankOneWeightedChart
    (w : {w : NumberField.InfinitePlace K // w.IsReal}) (e : Fin 2 ↪ Fin r)
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = realPlaceRankOne w e angleWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D (.ofIsReal w.property) c
      (e.injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) x) : ℂ) = ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ B : C(ℝ, E),
      (∀ θ, p (B θ) = include∞ ((coords).symm (realPlaceAngleCompact w e θ))) ∧
      (∀ θ, p (B θ) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ (ν : Fin r → ℂ) (x : ℝ),
          kpRealRankOneKernel D w e W φ g ν x =
            cotangentMellinWeight (kpRealRankOneParameter w e β ν) x •
              φ (B (cotangentAngle x) * g) := by
  let := D.adelicTopology
  obtain ⟨B, hB, hAmp⟩ :=
    exists_kpRealRankOneCotangentAmplitude D c w e hOpen hπ hA h01 U W hW χ β hβ
  refine ⟨B, hB, ?_, ?_⟩
  · intro θ
    rw [hB]
    exact realPlaceAngleCompact_mem_standardCompact w e θ
  · intro φ hφ g hg ν x
    simpa only [cotan_cotangentAngle, cotangentMellinWeight] using
      hAmp hφ hg ν (cotangentAngle x) (cotangentAngle_mem_Ioo x)

include hOpen hπ in
/-- The complex-place root kernel is a scalar polar weight times evaluation
in a lift of the signed compact angle chart. -/
theorem exists_kpComplexRankOneWeightedChart
    (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (e : Fin 2 ↪ Fin r)
    (hA : ∀ a : A, a ^ n = 1) (h01 : e 0 < e 1) {σ : RationalGL K r →* E}
    (U : @UnipotentLiftFamily K _ _ r E _ p σ D.adelicTopology)
    (W : E) (hW : p W = complexPlaceRankOne w e complexGLTwoWeyl) (χ : M →* ℂˣ) (β : ℂ)
    (hβ : ∀ x : Ioi (0 : ℝ), (χ (kpPlacePositiveCoroot D (.ofIsComplex w.property) c
      (e.injective.ne (one_ne_zero : (1 : Fin 2) ≠ 0)) x) : ℂ) = ((x : ℝ) : ℂ) ^ β) :
    letI := D.adelicTopology
    ∃ B : C(ℝ × ℝ, E),
      (∀ x, p (B x) = include∞ ((coords).symm (complexPlaceSignedPolarAngleCompact w e x))) ∧
      (∀ x : ℝ × ℝ, p (B (Real.arcsin x.1, x.2)) ∈ standardCompact K r) ∧
      ∀ {φ : E → ℂ}, Continuous φ → IsBorelInducedLaw p U M hM χ φ →
        ∀ {g : E}, p g ∈ standardCompact K r → ∀ (ν : Fin r → ℂ) (z : ℂ),
          kpComplexRankOneKernel w e D W φ g ν z =
            polarMellinWeight (kpComplexRankOneParameter w e β ν) z •
              φ (B (polarMellinAngleCoordinates z) * g) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨L, hL, hAmp⟩ :=
    exists_kpComplexRankOnePolarAmplitude w e D c hOpen hπ hA h01 U W hW χ β hβ
  obtain ⟨B, hB, hEq⟩ := exists_complexPlacePolarAngleLift w e
    (kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ) L hL
  refine ⟨B, hB, ?_, ?_⟩
  · intro x
    rw [hEq, hL]
    exact complexPlaceSignedPolarCompact_mem_standardCompact w e x
  · intro φ hφ hLaw g hg ν z
    have hcont := continuous_kpComplexRankOneKernel w e D hOpen hπ hA W hφ g ν
    have hEval : Continuous (fun x => φ (L x * g)) :=
      hφ.comp (L.continuous.mul_const g)
    have he := HasPolarAmplitude.eq_weight_smul (hAmp hLaw hg ν) hcont hEval z
    simpa only [polarMellinCoordinates, polarMellinAngleCoordinates,
      ← hEq (radialParameter ‖z‖, Complex.arg z)] using he

end Langlands.KazhdanPatterson
