import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatJacquetSum
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinWhittakerProductStatement

/-! # The global product formula specialized to Gauss test tensors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex InfinitePlace)
open KTheory Filter _root_.MeasureTheory
open Langlands.Global (Adeles HeckeCharacter FinitePlace AdeleQuotient RationalGL)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open KPRankTwoGaussExpansion
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "Pr" => kpNumberFieldAdelicProjection D
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The measure family for the product formula with standard complex coordinates. -/
def gaussProductMeasures
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _)) :
    ∀ v : V, @Measure (placeCompletion K v) (borel _) :=
  Sum.rec μ gaussComplexMeasure

variable {ψ : AddChar (Adeles K) Circle} {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ}
  {χ : HeckeCharacter K} {a : K}

omit [IsTotallyComplex K] in
private theorem mass_one (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (v : FinitePlace K) (hv : v ∉ S) :
    μ v (O (.inl v) : Set (placeCompletion K (.inl v))) = 1 := by
  have hd := (hμ v).2
  have hset : {x : placeCompletion K (.inl v) | ∀ z ∈ O (.inl v),
      (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (x * z) = 1} =
        (O (.inl v) : Set (placeCompletion K (.inl v))) := by
    ext x
    exact conductor_iff v ψ hψ hv x
  rw [hset] at hd
  generalize μ v (O (.inl v) : Set (placeCompletion K (.inl v))) = b at hd ⊢
  rcases le_total b 1 with h | h
  · exact h.antisymm (hd ▸ (show b * b ≤ b from mul_le_of_le_one_left' h))
  · exact le_antisymm (by simpa only [one_mul, hd] using mul_le_mul_left h b) h

local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ a ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

set_option maxHeartbeats 650000 in
private theorem flat_product_data (I : InductionData)
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hne : ∀ p : InfinitePlace K, F (.inr p) ≠ 0) (ν : P) :
    let Fν := kpFlatLocalTensorFactor D F ν
    (∀ v, Fν v ≠ 0) ∧
    (∀ v ∉ gaussWhittakerTensorPlaces S, ∀ k ∈ (D).liftedLevel v, Fν v k = 1) ∧
    (∀ x : (D).RestrictedLocalCovers,
      flatBorelFamily Pr ((D).restrictedTensor F) ν ((D).coverMap x) = ∏ᶠ v, Fν v (x v)) := by
  let _ := C.localTopology
  let Fν := kpFlatLocalTensorFactor D F ν
  have ht := C.gaussFlatWhittakerTestFamily I.levels ν htest
  refine ⟨?_, ?_, ?_⟩
  · rintro (v | p)
    · by_cases hv : v ∈ S
      · exact Function.ne_iff.mpr ⟨C.gaussWeylLift (.inl v),
          ((ht.2.2 ⟨v, hv⟩).2.1.trans_ne one_ne_zero : Fν (.inl v) (C.gaussWeylLift (.inl v)) ≠ 0)⟩
      · exact Function.ne_iff.mpr ⟨1, (ht.2.1 v hv).trans_ne one_ne_zero⟩
    · obtain ⟨z, hz⟩ := Function.ne_iff.mp (hne p)
      exact Function.ne_iff.mpr ⟨z, mul_ne_zero (Complex.exp_ne_zero _) hz⟩
  · rintro (v | p) hv k hk
    · have h : v ∉ S := by simpa using hv
      have hk' : k ∈ KPRankTwoWhittakerLevels.localLevel D I.levels v := by
        simpa only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right h] using hk
      simpa only [one_mul, ht.2.1 v h] using ht.1 v k hk' 1
    · exact (hv (inr_mem_gaussWhittakerTensorPlaces p)).elim
  · let U : Set V := {v | ¬ ∀ k ∈ (D).liftedLevel v, F v k = 1}
    have hU : U.Finite := eventually_cofinite.mp hF.eventually_eq_one
    exact flatBorelFamily_coverMap_eq_finprod D ν F hU (fun _ hv => not_not.mp hv)
      hF.restrictedTensor_coverMap

set_option maxHeartbeats 1800000 in
/-- Assuming the rank-two Whittaker product formula, the diagonal Whittaker coefficient
of the flat Eisenstein family equals the Jacquet sum times one nonzero constant for all
dominant parameters. -/
theorem exists_gaussWhittakerProduct [CompactSpace (AdeleQuotient K)]
    (hprod : KPRankTwoEisensteinWhittakerProductAt D C.gaussFlatRationalLift ε)
    (I : InductionData) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    {F : ∀ v : V, E[v] → ℂ} (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hf : letI := C.localTopology; letI := (D).adelicTopology
      (D).restrictedTensor F ∈ borelInducedFunctions Pr C.gaussUnipotentFamily H HB I.omegaStar)
    (haway : ∀ v : FinitePlace K, v ∉ S → F (.inl v) = C.gaussTameTestVector HB I.omegaStar v)
    (hsph : IsKPSphericalPureTensorOutside D (gaussWhittakerTensorPlaces S) ((D).restrictedTensor F))
    (hne : ∀ p : InfinitePlace K, F (.inr p) ≠ 0) :
    letI := C.localTopology
    letI := (D).adelicTopology
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (ν : P),
      IsKPEisensteinDominant (fun i => (![σ - 1, 0] : Fin 2 → ℝ) i + (ν i).re) → ∀ X : Kˣ,
      borelWhittakerCoefficient C.gaussUnipotentFamily ψ
        (kpEisensteinSeries D C.rationalLift (flatBorelFamily Pr (C.gaussWhittakerTorusSum F) ν))
        (C.rationalLift (GroupScheme.GeneralLinear.diagonalMatrixUnits K ![X, 1])) =
          κ * C.gaussFlatJacquetSum ψ μ X F ν := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  have hu (v : V) (x : Multiplicative (placeCompletion K v)) :
      localUpper D v x ∈ kpRankTwoWhittakerLocalUnipotent D C.gaussUnipotentFamily v ∧
      ((projection ((D).localCocycle v) (localUpper D v x) : RationalGL (placeCompletion K v) 2) :
        Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1 = Multiplicative.toAdd x := by
    refine ⟨C.gaussLocalUpper_mem_whittakerLocalUnipotent v x, ?_⟩
    rw [C.projection_gaussLocalUpper]
    change Matrix.transvection (0 : Fin 2) 1 (Multiplicative.toAdd x) 0 1 = _
    simp [Matrix.transvection]
  have hw : ∀ᶠ v in cofinite, C.gaussWeylLift v ∈ (D).liftedLevel v := by
    filter_upwards [(gaussWhittakerTensorPlaces S).finite_toSet.compl_mem_cofinite] with v hv
    rcases v with v | p
    · exact C.gaussWeylLift_mem_liftedLevel v (I.levels.tameAway v (by simpa using hv))
    · exact (hv (inr_mem_gaussWhittakerTensorPlaces p)).elim
  have hm : ∀ v : V, letI : MeasurableSpace (placeCompletion K v) := borel _
      (gaussProductMeasures μ v).IsAddHaarMeasure := by
    rintro (v | p)
    · exact (hμ v).1
    · exact gaussComplexMeasure_isAddHaarMeasure p
  have hO : ∀ᶠ v : FinitePlace K in cofinite,
      gaussProductMeasures μ (.inl v) (O (.inl v) : Set (placeCompletion K (.inl v))) = 1 := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv using mass_one hψ μ hμ v hv
  obtain ⟨κ, hκ, h⟩ := hprod C.isOpen_liftedLevel C.isLocalHomeomorph_projection
    C.gaussUnipotentFamily ψ hψ.1 hψ.2.1 hψ.2.2.1 (localUpper D) hu C.gaussWeylLift
    C.projection_gaussWeylLift hw (gaussProductMeasures μ) hm hO C.gaussRationalDiagonalComponents
    C.coverMap_gaussRationalDiagonalComponents
  refine ⟨κ, hκ, ?_⟩
  intro ν hν X
  obtain ⟨hle, hStar⟩ := I.isExtension.1
  obtain ⟨h1, h2, h3⟩ := C.flat_product_data I hF htest hne ν
  have he := (h S I.omega ![σ - 1, 0] I.isWhittakerCharacter.2.1 I.exponent hle HB I.omegaStar
    hStar (C.gaussWhittakerTorusSum F) (C.gaussWhittakerTorusSum_mem_kpEisensteinSections I hF haway hf)
    ((D).restrictedTensor F) hf (fun _ => rfl) (gaussWhittakerTensorPlaces S) hsph.2 ν hν
    (kpFlatLocalTensorFactor D F ν) h1 h2 h3 (C.gaussRationalDiagonalComponents ![X, 1])).2
  rw [C.coverMap_gaussRationalDiagonalComponents] at he
  exact he

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
