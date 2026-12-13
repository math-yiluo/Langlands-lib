import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatFiniteExpansion
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatInfiniteExpansion

/-! # The Jacquet sum for the deformed Gauss test tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex InfinitePlace)
open KTheory _root_.MeasureTheory
open Langlands.Global (Adeles HeckeCharacter FinitePlace)
open Langlands.Global.HeckeEulerProduct (inverseEulerProduct)
open Langlands.Covering.GenuineAutomorphic
open KPRankTwoGaussExpansion
open scoped Classical NumberField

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
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "y" => C.gaussRationalDiagonalComponents
local notation "w₀" => C.gaussWeylLift
local notation "Q" => (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 C.rationalLift

/-- The sum of products of local Jacquet integrals at the lift of `diag(X,1)`.
The measure in each complex coordinate is the usual volume measure. -/
def gaussFlatJacquetSum (ψ : AddChar (Adeles K) Circle)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _)) (X : Kˣ)
    (F : ∀ v : V, E[v] → ℂ) (ν : P) : ℂ :=
  ∑' q : Q,
    (∏ p : InfinitePlace K,
      letI : MeasurableSpace (placeCompletion K (.inr p)) := borel _
      kpRankTwoWhittakerLocalJacquetIntegral (localUpper D (.inr p))
        (ψ.compAddMonoidHom (kpAdeleSingle (.inr p))) (gaussComplexMeasure p)
        (kpFlatLocalTensorFactor D F ν (.inr p)) (y q.out (.inr p)) (w₀ (.inr p)) (y ![X, 1] (.inr p))) *
    ∏' v : FinitePlace K,
      letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      kpRankTwoWhittakerLocalJacquetIntegral (localUpper D (.inl v))
        (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)
        (kpFlatLocalTensorFactor D F ν (.inl v)) (y q.out (.inl v)) (w₀ (.inl v)) (y ![X, 1] (.inl v))

private theorem cancel_weights {ι : Type*} (A B J : ι → ℂ) (W : ℂˣ) (z c g r : ℂ)
    (hA : ∀ i, A i = B i * W * z) (hB : r * (∑' i, B i * J i) = c * (W : ℂ)⁻¹ * g) :
    r * (∑' i, A i * J i) = c * z * g := by
  have he : (∑' i, A i * J i) = (∑' i, B i * J i) * ((W : ℂ) * z) := by
    rw [← tsum_mul_right]
    exact tsum_congr fun i => by rw [hA]; ring
  rw [he, ← mul_assoc, hB]
  field_simp

variable {ψ : AddChar (Adeles K) Circle} {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ}
  [IsPrincipalIdealRing R[K, S]]

set_option maxHeartbeats 1500000 in
/-- Dividing the Jacquet sum by the inverse Euler product gives the Gauss norm series
multiplied by the measured finite scalar and the entire complex factor. -/
theorem gaussFlatJacquetSum_eq_normTwist {X : R[K, S]} {φ : KPGaussSeriesCharacter K S n}
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (hφ : φ.HasAbsoluteExponent σ)
    (I : KPRankTwoGaussWhittakerInduction C S ψ (X : K) ε (fun v => localUpper D (Sum.inl v))
      (fun v => C.gaussWeylLift (Sum.inl v)) χ.val σ)
    {x : Kˣ} (hx : (X : K) = (x : K)) (B : C.GaussComplexFamilies I.omega ψ x)
    {F : ∀ v : V, E[v] → ℂ} (ν : P)
    (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hf : letI := C.localTopology; letI := (D).adelicTopology
      (D).restrictedTensor F ∈ borelInducedFunctions (kpNumberFieldAdelicProjection D)
        C.gaussUnipotentFamily H HB I.omegaStar)
    (hInf : ∀ p, F (.inr p) = C.gaussComplexTestVector ε p (B.f p (B.e p)))
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (T : KPGaussRepresentativeFamily ψ S n X)
    (h32 : (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re) :
    (inverseEulerProduct (kpRankTwoGaussShiftedRootCharacter n χ.val ν) 1)⁻¹ *
        C.gaussFlatJacquetSum ψ μ x F ν =
      finiteGaussExpansionConstant S n I.levelIdeal μ * B.factor ν *
        kpGaussDirichletSeriesNormTwist hζ ε⁻¹ ψ X φ T χ (kpRankTwoRootGap ν) := by
  let _ := C.localTopology
  have hne (p : InfinitePlace K) : ∃ z, F (.inr p) z ≠ 0 := by
    rw [hInf p]
    exact Function.ne_iff.mp (C.gaussComplexTestVector_ne_zero ε p (B.nonzero p _))
  let A := C.gaussWhittakerFlatSectionData I ν hF htest hf hne
  let t : Fin 2 → Kˣ := ![x, 1]
  have ht : (X : K) = (t 0 : K) / (t 1 : K) := hx.trans (div_one _).symm
  obtain ⟨W, hW, hJ⟩ := C.gaussFlatInfiniteJacquetProduct I B F hInf ν
  have hfin := C.gaussFlatFiniteWhittakerCoefficient_eq_normTwist χ hφ I ν hF htest hf hne
    hψ μ hμ t ht W hW T h32
  unfold gaussFlatJacquetSum
  refine cancel_weights (ι := Q) _ (fun q => infWeight D A y q.out)
    (fun q => ∏' v, jacquetFactor D A ψ μ y t q.out v) W _ _ _ _ (fun q => hJ q.out) hfin

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
