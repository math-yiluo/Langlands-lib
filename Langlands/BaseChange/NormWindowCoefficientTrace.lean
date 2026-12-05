import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.NormDeterminantWindowMeasure
import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction

/-! # Formal degree and the trace of a norm-windowed coefficient -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u v uV

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [Module.Finite K F]
  [IsModuleTopology K F] {n : ℕ}

/-- The integrated inverse coefficient `g ↦ w_k g * ℓ (π g⁻¹ v)`, cut off by the norm
determinant window `w_k`, acts by `x ↦ (d⁻¹ * ℓ x) • v`, where `d` is the formal degree for
the window measure. This operator has rank at most one. -/
theorem integratedAction_normWindowCoefficient
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsSmooth π)
    (v : V) (ℓ : SmoothDual π) (k : ℕ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := centralQuotientMeasurableSpace F n
    haveI := centralQuotientBorelSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (d : ℝ),
      IsCentralFormalDegree (normDeterminantWindowMeasure (K := K) k μ) π d →
      ∀ φ : SchwartzBruhat (GeneralLinear n F),
        (∀ g, φ g = determinantWindow K k g * ℓ.val (π g⁻¹ v)) →
        ∀ x : V, Hecke.integratedAction μ π hπ φ x = ((d : ℂ)⁻¹ * ℓ.val x) • v := by
  intro μ _ d hd φ hφ x
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨L, hL⟩ := exists_smoothDual_pairing_ne_zero_of_ne_zero π hπ exists_compact_openSubgroup_le
    (Hecke.integratedAction μ π hπ φ x - ((d : ℂ)⁻¹ * ℓ.val x) • v) hne
  apply hL
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, Hecke.integratedAction_dual]
  obtain ⟨a, ha, haInt, haVal⟩ := hd.2 x v L ℓ
  change _ = (d : ℂ)⁻¹ * ℓ.val x * L.val v
  rw [← haVal, normDeterminantWindowMeasure, centralDegreeWindowMeasure,
    integral_map QuotientGroup.continuous_mk.measurable.aemeasurable haInt.1,
    ← integral_indicator (isOpen_degreeWindow_normDeterminantOrder (K := K) k).measurableSet]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  beta_reduce
  rw [hφ, determinantWindow_eq_indicator_degreeWindow]
  by_cases hg : g ∈ degreeWindow (normDeterminantOrderHom (K := K)) k 0
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul, ha, mul_comm]
    rfl
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul, zero_mul]

/-- The trace of the norm-windowed coefficient integrated against an endomorphism
is the inverse formal degree times `ℓ (A v)`. -/
theorem twistedDistribution_normWindowCoefficient
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (A : Module.End ℂ V) (v : V) (ℓ : SmoothDual π) (k : ℕ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := centralQuotientMeasurableSpace F n
    haveI := centralQuotientBorelSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (d : ℝ),
      IsCentralFormalDegree (normDeterminantWindowMeasure (K := K) k μ) π d →
      ∀ φ : SchwartzBruhat (GeneralLinear n F),
        (∀ g, φ g = determinantWindow K k g * ℓ.val (π g⁻¹ v)) →
        twistedDistribution μ π hπ A φ = (d : ℂ)⁻¹ * ℓ.val (A v) := by
  intro μ _ d hd φ hφ
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  exact twistedDistribution_eq_of_integratedAction μ π hπ A φ _ ℓ.val v
    (integratedAction_normWindowCoefficient π hπ.1 v ℓ k μ d hd φ hφ)

end Langlands.BaseChange
