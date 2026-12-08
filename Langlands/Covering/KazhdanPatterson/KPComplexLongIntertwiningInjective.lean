import Langlands.Covering.KazhdanPatterson.KPComplexJacquetComparison
import Langlands.Covering.KazhdanPatterson.KPComplexPhaseIntegralCompact
import Langlands.Global.RankinSelberg.ComplexCompactDifferenceDensity
import Langlands.Global.RankinSelberg.ComplexWhittakerSmoothExtension
import Langlands.Representation.Archimedean.ComplexStandardIrreducibleCriterionProof
import Langlands.Representation.Archimedean.ComplexStandardHomTransposeProof

/-!
# Injectivity of the long intertwining integral on the exceptional principal series

On the `U(m+1)`-finite vectors the long intertwining integral is a `(𝔤, K)`-intertwining map to
the `U(m+1)`-finite vectors of the principal series of the reversed characters. Its kernel is a
`(𝔤, K)`-submodule of an irreducible module (the exceptional characters are in the Langlands
order and unlinked) and is proper (some `U(m+1)`-finite vector has nonzero integral at `w₀`), so it
is zero. Averaging a smooth vector in the kernel against the central polynomial weights on
`U(m+1)` gives `U(m+1)`-finite vectors in the kernel approximating it uniformly on `U(m+1)`, so
the smooth vector is zero as well.
-/

noncomputable section

open MeasureTheory
open scoped TensorProduct NNReal Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean
open Langlands.Archimedean.ComplexDuality (exists_diagonalUnits_mul_upperUnipotent_mul_unitary)
open Langlands.GeneralLinear (upperUnipotent weylLong)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Global.RankinSelbergGlobal.ComplexGodement (compactMatrixHaar)
open Global.RankinSelbergGlobal.ComplexCentralPolynomialWeight (complexCentralPolynomialWeight)
open Global.RankinSelbergGlobal.ComplexCompactDifferenceDensity (convolution convolution_error
  exists_standard_convolution)
open Global.RankinSelbergGlobal.ComplexCompactSmoothDifferences (compactFunctionDifference
  CompactProfileDifferenceBound)
open Global.RankinSelbergGlobal.ComplexCompactDifferences (displacementProduct)
open Global.RankinSelbergGlobal.ComplexWhittakerSmoothExtension (exists_smooth_compact_difference_bound)

local instance longIntertwiningInjectiveNMeasurable (m : ℕ) :
    MeasurableSpace (upperUnipotent m ℂ) := borel _
local instance longIntertwiningInjectiveNBorel (m : ℕ) : BorelSpace (upperUnipotent m ℂ) := ⟨rfl⟩
local instance longIntertwiningInjectiveKMeasurable (m : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin m) ℂ) := borel _
local instance longIntertwiningInjectiveKBorel (m : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin m) ℂ) := ⟨rfl⟩

/-- Right translation commutes with the phase-twisted open-cell integral. -/
theorem phaseIntegral_rightTranslation {r : ℕ} (θ : UnipotentPhase r) (μ : AdditiveHaarMeasure ℂ)
    (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) (k : Langlands.GeneralLinear (r + 1) ℂ) :
    phaseIntegral θ μ (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (r + 1) ℂ) k f) =
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (r + 1) ℂ) k (phaseIntegral θ μ f) := by
  funext g
  show ∫ u, f (weylLong (r + 1) ℂ * u.val * g * k) * θ.toFun u ∂entryHaar μ (r + 1) =
    ∫ u, f (weylLong (r + 1) ℂ * u.val * (g * k)) * θ.toFun u ∂entryHaar μ (r + 1)
  simp only [mul_assoc]

variable {m : ℕ} {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i)) {n : ℕ} (hn : 0 < n)
  (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))

include hn hexc in
/-- The integrand of the long intertwining integral of a vector of the exceptional principal
series is integrable for the entry-product Lebesgue measure. -/
theorem integrable_trivialPhaseIntegrand {f : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hf : f ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ))
    (g : Langlands.GeneralLinear (m + 1) ℂ) :
    Integrable (fun u : upperUnipotent (m + 1) ℂ =>
      f (weylLong (m + 1) ℂ * u.val * g) * (trivialPhase m).toFun u)
      (entryHaar lebesgueHaar (m + 1)) := by
  have hf' : f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) := by
    rw [principalSeries_eq_exceptionalData (hχ := hχ)]
    exact hf
  have h := integrable_longIntertwining_entryHaar hχ hn hexc hf' g
  have hw : (GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ = weylLong (m + 1) ℂ :=
    GeneralLinear.weylLong_inv (m + 1) ℂ
  simp only [hw] at h
  simpa only [trivialPhase, mul_one] using h

/-- The long intertwining integral for the entry-product Lebesgue measure, as a linear map on
the `U(m+1)`-finite vectors of the exceptional principal series. -/
def longIntertwiningLinear :
    kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
        (unitaryCompact ℂ (m + 1)) →ₗ[ℂ] (Langlands.GeneralLinear (m + 1) ℂ → ℂ) where
  toFun f := phaseIntegral (trivialPhase m) lebesgueHaar f
  map_add' f h := by
    funext g
    simp only [phaseIntegral, Pi.add_apply, Submodule.coe_add, add_mul]
    exact integral_add (integrable_trivialPhaseIntegrand hχ hn hexc f.2.1 g)
      (integrable_trivialPhaseIntegrand hχ hn hexc h.2.1 g)
  map_smul' c f := by
    funext g
    simp only [phaseIntegral, RingHom.id_apply, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
      mul_assoc, integral_const_mul]

/-- The long intertwining integral of a `U(m+1)`-finite vector is a `U(m+1)`-finite vector of
the principal series of the reversed characters. -/
theorem longIntertwiningLinear_mem
    (f : kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
      (unitaryCompact ℂ (m + 1))) :
    longIntertwiningLinear hχ hn hexc f ∈
      kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1)) := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · have hf' : (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) ∈
        principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) := by
      rw [principalSeries_eq_exceptionalData (hχ := hχ)]
      exact f.2.1
    have h := longIntertwining_mem_entryHaar hχ hn hexc lebesgueHaar hf'
    rw [longIntertwining_entryHaar_eq_phaseIntegral,
      principalSeries_reverse_eq_exceptionalData (hχ := hχ)] at h
    exact h
  · rw [mem_kFiniteVectors_iff]
    let L := longIntertwiningLinear hχ hn hexc
    let V := kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
      (unitaryCompact ℂ (m + 1))
    let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (m + 1) ℂ)
    let P := Submodule.span ℂ (Set.range fun k : unitaryCompact ℂ (m + 1) =>
      R (k : Langlands.GeneralLinear (m + 1) ℂ) (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ))
    have hP : FiniteDimensional ℂ P := (mem_kFiniteVectors_iff _ _ _).mp f.2.2
    have hmem (k : unitaryCompact ℂ (m + 1)) :
        R (k : Langlands.GeneralLinear (m + 1) ℂ) (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) ∈ V :=
      rightTranslation_mem_kFiniteFunctions_complexStandardModule (m + 1) _ f.2 k.2
    have hPV : P ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
    have : FiniteDimensional ℂ (P.comap V.subtype) :=
      LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hPV).symm
    refine Submodule.finiteDimensional_of_le (S₂ := (P.comap V.subtype).map L)
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨_, hmem k⟩, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    exact phaseIntegral_rightTranslation _ _ _ _

/-- The long intertwining integral for the entry-product Lebesgue measure, from the
`U(m+1)`-finite vectors of the exceptional principal series to those of the principal series of
the reversed characters. -/
def longIntertwiningKFinite :
    kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
        (unitaryCompact ℂ (m + 1)) →ₗ[ℂ]
      kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1)) :=
  (longIntertwiningLinear hχ hn hexc).codRestrict _ (longIntertwiningLinear_mem hχ hn hexc)

theorem coe_longIntertwiningKFinite
    (f : kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
      (unitaryCompact ℂ (m + 1))) :
    ((longIntertwiningKFinite hχ hn hexc f : kFiniteFunctions
        (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1))) : Langlands.GeneralLinear (m + 1) ℂ → ℂ) =
      phaseIntegral (trivialPhase m) lebesgueHaar f :=
  rfl

/-- The long intertwining integral is a `(𝔤, K)`-intertwining map on the `U(m+1)`-finite
vectors. -/
theorem isComplexStandardIntertwining_longIntertwiningKFinite :
    IsComplexStandardIntertwining (m + 1)
      (complexStandardRep (m + 1) (exceptionalData m χ hχ).reverse)
      (complexStandardLie (m + 1) (exceptionalData m χ hχ).reverse) (exceptionalData m χ hχ)
      (longIntertwiningKFinite hχ hn hexc) := by
  refine ComplexStandardHomTransposeProof.isComplexStandardIntertwining_of
    (fun k f => Subtype.ext ?_) (fun X f => Subtype.ext ?_)
  · rw [coe_longIntertwiningKFinite, principalSeriesRep_apply_coe, principalSeriesRep_apply_coe,
      coe_longIntertwiningKFinite]
    exact phaseIntegral_rightTranslation _ _ _ _
  · rw [coe_longIntertwiningKFinite, principalSeriesLie_one_tmul_apply_coe,
      principalSeriesLie_one_tmul_apply_coe, coe_longIntertwiningKFinite]
    exact (rightDerivative_phaseIntegral lebesgueHaar _ _
      (isStrictlyDominant_exponent (hχ := hχ) hn hexc) f.2.1
      (rightDerivative_mem_kFiniteFunctions_complexStandardModule (m + 1) _ f.2 X).1 X rfl).symm

include hχ hn hexc in
/-- The long intertwining integral is injective on the `U(m+1)`-finite vectors of the
exceptional principal series. -/
theorem injective_longIntertwiningKFinite (hmn : m + 1 ≤ n) :
    Function.Injective (longIntertwiningKFinite hχ hn hexc) := by
  have hA := isComplexStandardIntertwining_longIntertwiningKFinite hχ hn hexc
  have hker := isGKSubmodule_ker_of_intertwine hA.map_complexStandardRep
    hA.map_complexStandardLie
  have hirr := complexStandardIrreducibleCriterion (m + 1) (exceptionalData m χ hχ)
    length_exceptionalData (isComplexLanglandsOrdered_exceptionalData hn hexc)
    (isComplexUnlinked_exceptionalData hmn hexc)
  rcases hirr.2 _ hker.1 hker.2 with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exfalso
    obtain ⟨f, hf, hne⟩ := exists_kFinite_longIntertwining_ne_zero hχ hn hexc
    have hf0 : (⟨f, hf⟩ : kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
        (unitaryCompact ℂ (m + 1))) ∈ LinearMap.ker (longIntertwiningKFinite hχ hn hexc) :=
      h ▸ Submodule.mem_top
    have h0 := congrArg (fun F : kFiniteFunctions
        (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1)) => (F : Langlands.GeneralLinear (m + 1) ℂ → ℂ)
          (weylLong (m + 1) ℂ)) (LinearMap.mem_ker.mp hf0)
    simp only [coe_longIntertwiningKFinite, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
    exact hne (by rw [longIntertwining_entryHaar_eq_phaseIntegral]; exact h0)

include hχ hn hexc in
/-- A smooth vector of the exceptional principal series whose long intertwining integral
vanishes is zero. -/
theorem eq_zero_of_phaseIntegral_eq_zero (hmn : m + 1 ≤ n)
    {F : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hF : F ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ))
    (h0 : phaseIntegral (trivialPhase m) lebesgueHaar F = 0) : F = 0 := by
  let ds := exceptionalData m χ hχ
  let φ : Matrix.unitaryGroup (Fin (m + 1)) ℂ → ℂ := fun k => F (Unitary.toUnits k)
  have hφ : Continuous φ := hF.1.continuous.comp continuous_unitary_toUnits
  obtain ⟨D, hD, hDb⟩ := exists_smooth_compact_difference_bound hF.1 1
  have hsmall (k : Matrix.unitaryGroup (Fin (m + 1)) ℂ) (ε : ℝ) (hε : 0 < ε) :
      ‖φ k‖ ≤ D * ε := by
    obtain ⟨w, W, hw, hWc, hPos, hwW, hcentral, hMass, hMoment⟩ :=
      complexCentralPolynomialWeight (m + 1) ε hε
    obtain ⟨f, hf⟩ := exists_standard_convolution ds F hF w hw
    have herr := convolution_error w W hWc hPos hwW hcentral hMass hφ hD hDb hMoment.le
    have hf0 : f = 0 := by
      apply injective_longIntertwiningKFinite hχ hn hexc hmn
      rw [map_zero]
      apply Subtype.ext
      funext g
      rw [coe_longIntertwiningKFinite, phaseIntegral_eq_integral (compactMatrixHaar (m + 1))
        lebesgueHaar ds (trivialPhase m) (isStrictlyDominant_exponent (hχ := hχ) hn hexc)
        w.continuous continuous_unitary_toUnits hF f.2.1 hf g, h0]
      simp
    have hconv : convolution w φ k = 0 := by
      have h := hf (Unitary.toUnits k)
      rw [hf0] at h
      unfold Global.RankinSelbergGlobal.ComplexCompactDifferenceDensity.convolution φ
      simp_rw [Unitary.toUnits.map_mul]
      exact h.symm
    have hk := herr [] (by simp) k
    simpa [compactFunctionDifference, displacementProduct, hconv] using hk
  have hK (k : Matrix.unitaryGroup (Fin (m + 1)) ℂ) : φ k = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    have h := hsmall k (ε / (D + 1)) (div_pos hε (by linarith))
    calc
      ‖φ k‖ ≤ D * (ε / (D + 1)) := h
      _ ≤ 0 + ε := by
        rw [zero_add, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  funext x
  obtain ⟨a, u, k, hk, rfl⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitary x
  let k₀ : Matrix.unitaryGroup (Fin (m + 1)) ℂ := ⟨k.val, hk⟩
  have hk₀ : Unitary.toUnits k₀ = k := Units.ext rfl
  rw [hF.2 a u k, ← hk₀]
  change _ * φ k₀ = 0
  rw [hK k₀, mul_zero]

include hχ in
/-- The long intertwining integral is injective on the exceptional principal series, for every
Haar measure (the third assertion of `KPComplexExceptionalWhittakerStatement`). -/
theorem longIntertwining_injective (hmn : m + 1 ≤ n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        (∀ g, kpComplexLongIntertwiningIntegral μ f g = 0) → f = 0 := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  intro μ hμ f hf h0
  have hn : 0 < n := by omega
  obtain ⟨c, hc, rfl⟩ := exists_eq_smul_entryHaar (m := m) lebesgueHaar μ hμ
  rw [principalSeries_eq_exceptionalData (hχ := hχ)] at hf
  refine eq_zero_of_phaseIntegral_eq_zero hχ hn hexc hmn hf (funext fun g => ?_)
  have h := h0 g
  rw [longIntertwining_smul_measure, longIntertwining_entryHaar_eq_phaseIntegral, Pi.smul_apply,
    smul_eq_mul] at h
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc.ne')
  exact (mul_eq_zero.mp h).resolve_left hc'

end Langlands.KazhdanPatterson.ComplexExceptional
