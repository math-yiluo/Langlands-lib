import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalData

/-! # The local Jacquet factors at the places of `S` and the levels for the expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open scoped NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (KTheory.placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection 2 (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot 3)
    (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (KTheory.placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

include hcoeff hTor in
/-- **The Jacquet factors at the places of `S`.** Under the support and Kubota conditions of the
test sections and the description `L_v = 𝔄 𝒪_v` of the level ideals, the Jacquet factor at
`v ∈ S` of every term is the local weight of `g_v` times the integral of `ψ_v(-x)` over the
lattice of order `e_v + ord_v(X)`. -/
theorem jacquetFactor_of_mem_S [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    (U : letI := (D₀).adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection (D₀)) σ₀)
    {𝔄 : Ideal (𝓞 K)} (h𝔄 : 𝔄 ≠ ⊥) (hS𝔄 : ∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal)
    (hIdeal : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : kpNumberFieldIntegralRings (K := K)
      (.inl v.val)), x ∈ P.L.idealAt v ↔ ∃ a ∈ 𝔄,
        ∃ z : kpNumberFieldIntegralRings (K := K) (.inl v.val),
          (x : KTheory.placeCompletion K (.inl v.val)) =
            algebraMap K (KTheory.placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    (hLpow : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : kpNumberFieldIntegralRings (K := K)
      (.inl v.val)), x ∈ P.L.idealAt v →
        ∃ a : KTheory.placeCompletion K (.inl v.val),
          a ^ n = 1 + (x : KTheory.placeCompletion K (.inl v.val)))
    (hsupp : ∀ v : {v : FinitePlace K // v ∈ S},
      ∀ g ∈ Function.support (P.F (.inl v.val)),
        ∃ t ∈ kpRankTwoWhittakerLocalTorus (D₀) S (.inl v.val),
          ∃ u' ∈ kpRankTwoWhittakerLocalUnipotent (D₀) U (.inl v.val),
            ∃ k ∈ KPRankTwoWhittakerLevels.localLevel (D₀) P.L v.val, g = t * u' * k * P.w₀ v.val)
    (hFw₀ : ∀ v : {v : FinitePlace K // v ∈ S}, P.F (.inl v.val) (P.w₀ v.val) = 1)
    (hKub : ∀ v : {v : FinitePlace K // v ∈ S},
      ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v.val), x ∈ P.L.idealAt v →
        P.u v.val (Multiplicative.ofAdd (x : KTheory.placeCompletion K (.inl v.val))) ∈
          (P.L.splitAt v).range)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    (γ : Fin 2 → Kˣ) (v : FinitePlace K) (hv : v ∈ S) :
    letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
    jacquetFactor (D₀) P ψ μ y t γ v =
      kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar (.inl v) (gElt (D₀) P y t γ v) *
        ∫ x in (FML.lattice (KTheory.placeCompletion K (.inl v))
          ((idealOrder 𝔄 v : ℤ) + lElt t v) : Set _), localAddChar ψ v (-x) ∂μ v := by
  let _ : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (KTheory.placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have he1 : 1 ≤ idealOrder 𝔄 v := one_le_idealOrder h𝔄 ((hS𝔄 v).mp hv)
  have hI := mem_idealAt_iff_lattice h𝔄 v (P.L.idealAt ⟨v, hv⟩) (hIdeal ⟨v, hv⟩)
  have hunit : ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v), x ∈ P.L.idealAt ⟨v, hv⟩ →
      IsUnit (1 + x) := fun x hx =>
    isUnit_one_add_of_lattice v x (e := (idealOrder 𝔄 v : ℤ)) (by exact_mod_cast he1)
      ((hI _).mp ⟨x, hx, rfl⟩)
  have hl : FML.ord (KTheory.placeCompletion K (.inl v))
      (((mapPlaceUnit (.inl v) (t 1) : (KTheory.placeCompletion K (.inl v))ˣ) :
        KTheory.placeCompletion K (.inl v)) *
        (((mapPlaceUnit (.inl v) (t 0))⁻¹ : (KTheory.placeCompletion K (.inl v))ˣ) :
          KTheory.placeCompletion K (.inl v))) = ((-lElt t v : ℤ) : WithTop ℤ) := by
    rw [← rElt_eq]
    exact ord_rElt t v
  exact jacquetIntegral_of_mem (D₀) S P.hB P.ωStar U P.L P.F P.u P.hu P.w₀ P.hw₀ ψ hv
    (hsupp ⟨v, hv⟩) (hLpow ⟨v, hv⟩) hunit (hFw₀ ⟨v, hv⟩) (hKub ⟨v, hv⟩) (P.hFtorus v)
    (P.hFright v) (μ v) (y γ (.inl v)) (y t (.inl v)) (gElt (D₀) P y t γ v) rfl
    (projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inl v))
    (projection_gElt hζ hc ρ hJ s hs hcoeff hTor P y t hy γ v) hI hl

theorem algebraMap_integer_mem (v : FinitePlace K) (a : 𝓞 K) :
    algebraMap K (KTheory.placeCompletion K (.inl v)) ((a : 𝓞 K) : K) ∈
      kpNumberFieldIntegralRings (K := K) (.inl v) := by
  by_cases ha : a = 0
  · rw [ha]
    simp
  · obtain ⟨k, hk⟩ := exists_intValuation_eq_exp v ha
    refine (mem_integralRing_iff_ord' v _).mpr ?_
    rw [ord_algebraMap_integer v ha hk]
    exact WithTop.coe_le_coe.mpr (by omega)

/-- **The unipotent elements of the levels.** For `a ∈ 𝔄` and `z ∈ 𝒪_v`, the unipotent lift of
`a z` lies in the local level: in the Kubota level at a place of `S`, in the lifted level
outside `S`. -/
theorem u_mem_localLevel {𝔄 : Ideal (𝓞 K)}
    (hIdeal : ∀ (v : {v : FinitePlace K // v ∈ S}) (x : kpNumberFieldIntegralRings (K := K)
      (.inl v.val)), x ∈ P.L.idealAt v ↔ ∃ a ∈ 𝔄,
        ∃ z : kpNumberFieldIntegralRings (K := K) (.inl v.val),
          (x : KTheory.placeCompletion K (.inl v.val)) =
            algebraMap K (KTheory.placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z)
    (hKub : ∀ v : {v : FinitePlace K // v ∈ S},
      ∀ x : kpNumberFieldIntegralRings (K := K) (.inl v.val), x ∈ P.L.idealAt v →
        P.u v.val (Multiplicative.ofAdd (x : KTheory.placeCompletion K (.inl v.val))) ∈
          (P.L.splitAt v).range)
    (v : FinitePlace K) {a : 𝓞 K} (ha : a ∈ 𝔄) {z : KTheory.placeCompletion K (.inl v)}
    (hz : z ∈ kpNumberFieldIntegralRings (K := K) (.inl v)) :
    P.u v (Multiplicative.ofAdd
      (algebraMap K (KTheory.placeCompletion K (.inl v)) ((a : 𝓞 K) : K) * z)) ∈
        KPRankTwoWhittakerLevels.localLevel (D₀) P.L v := by
  have hmem : algebraMap K (KTheory.placeCompletion K (.inl v)) ((a : 𝓞 K) : K) * z ∈
      kpNumberFieldIntegralRings (K := K) (.inl v) :=
    mul_mem (algebraMap_integer_mem v a) hz
  unfold KPRankTwoWhittakerLevels.localLevel
  by_cases hv : v ∈ S
  · rw [dite_eq_left hv]
    exact hKub ⟨v, hv⟩ ⟨_, hmem⟩ ((hIdeal ⟨v, hv⟩ _).mpr ⟨a, ha, ⟨z, hz⟩, rfl⟩)
  · rw [dite_eq_right hv, eq_upperHom _ n (degree_ne_zero _) coefficient_pow (P.u v) (P.hu v)]
    exact localUpper_mem_liftedLevel (D₀) (.inl v) (P.L.tameAway v hv) hmem

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
