import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalIntegral

/-! # The local Jacquet integrals of the rank-two Whittaker calculation at the places of `S` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤
    borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (L : KPRankTwoWhittakerLevels D S)
  (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
  (ψ : AddChar (Adeles K) Circle)

include hu hw₀ in
/-- **The local Jacquet integral at a place of `S`.** If the level ideal at `v` is the lattice
of order `e`, `h` lies over `diag(t₀, t₁)` with `ord(t₀ / t₁) = l`, and `g = η · w₀ h w₀⁻¹` lies
over the diagonal torus, then the local integral is the local weight of `g` times the integral of
`ψ_v(-x)` over the lattice of order `e + l`. -/
theorem jacquetIntegral_of_mem {v : FinitePlace K} (hv : v ∈ S)
    (hsupp : ∀ g ∈ Function.support (F (.inl v)),
      ∃ t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v),
        ∃ u' ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v),
          ∃ k ∈ KPRankTwoWhittakerLevels.localLevel D L v, g = t * u' * k * w₀ v)
    (hLpow : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      ∃ a : placeCompletion K (.inl v), a ^ n = 1 + (x : placeCompletion K (.inl v)))
    (hunit : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      IsUnit (1 + x))
    (hFw₀ : F (.inl v) (w₀ v) = 1)
    (hKub : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ →
      u v (Multiplicative.ofAdd (x : placeCompletion K (.inl v))) ∈ (L.splitAt ⟨v, hv⟩).range)
    (hFtorus : ∀ (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)
    (hFright : IsRightInvariantUnder (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    (η h g : (D.localCocycle (.inl v)).Extension) (hηg : η * (w₀ v * h * (w₀ v)⁻¹) = g)
    {t s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hh : projection (D.localCocycle (.inl v)) h = diagonalMatrixUnits _ t)
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    {e : ℤ} (hI : ∀ y : placeCompletion K (.inl v),
      (∃ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ L.idealAt ⟨v, hv⟩ ∧
        (x : placeCompletion K (.inl v)) = y) ↔ y ∈ FML.lattice (placeCompletion K (.inl v)) e)
    {l : ℤ} (hl : FML.ord (placeCompletion K (.inl v))
      ((t 1 : placeCompletion K (.inl v)) * (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) :
        placeCompletion K (.inl v))) = ((-l : ℤ) : WithTop ℤ)) :
    kpRankTwoWhittakerLocalJacquetIntegral (u v) (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) μ
        (F (.inl v)) η (w₀ v) h =
      kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) g *
        ∫ x in (FML.lattice (placeCompletion K (.inl v)) (e + l) : Set _),
          localAddChar ψ v (-x) ∂μ := by
  classical
  obtain ⟨r, hrdef⟩ : ∃ r : placeCompletion K (.inl v), r = (t 1 : placeCompletion K (.inl v)) *
      (((t 0)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) := ⟨_, rfl⟩
  rw [← hrdef] at hl
  have hmem : ∀ x : placeCompletion K (.inl v),
      x * r ∈ FML.lattice (placeCompletion K (.inl v)) e ↔
        x ∈ FML.lattice (placeCompletion K (.inl v)) (e + l) := by
    intro x
    simp only [FML.mem_lattice, FML.ord_mul, hl]
    generalize FML.ord (placeCompletion K (.inl v)) x = o
    induction o using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      omega
  have hint : ∀ x : placeCompletion K (.inl v),
      ((ψ.compAddMonoidHom (kpAdeleSingle (.inl v)) (-x) : Circle) : ℂ) *
          F (.inl v) (η * w₀ v * u v (Multiplicative.ofAdd x) * h) =
        (FML.lattice (placeCompletion K (.inl v)) (e + l) : Set _).indicator
          (fun x => kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) g *
            localAddChar ψ v (-x)) x := by
    intro x
    rw [jacquet_integrand_eq D u hu w₀ η h hh x, hηg, mul_assoc x, ← hrdef,
      section_weyl_upper_of_mem D S hB ωStar U L F u hu w₀ hw₀ hv hsupp hLpow hunit hFw₀ hKub
        hFtorus hFright hg]
    by_cases hx : x ∈ FML.lattice (placeCompletion K (.inl v)) (e + l)
    · rw [Set.indicator_of_mem (show x ∈ (FML.lattice (placeCompletion K (.inl v)) (e + l) :
        Set _) from hx), ite_eq_left ((hI _).mpr ((hmem x).mpr hx)), mul_comm]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ (FML.lattice (placeCompletion K (.inl v)) (e + l) :
        Set _) from hx), ite_eq_right (fun h => hx ((hmem x).mp ((hI _).mp h))), mul_zero]
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  rw [integral_congr_ae (Filter.Eventually.of_forall hint),
    integral_indicator (isClosed_lattice (e + l)).measurableSet, integral_const_mul]

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
