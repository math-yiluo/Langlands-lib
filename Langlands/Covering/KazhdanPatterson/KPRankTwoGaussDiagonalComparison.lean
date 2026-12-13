import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussGlobalProduct
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussKFiniteControl
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussCompactFinite
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussContinuedFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussEulerNormalizer
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSelfDualHaar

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
local notation "Pr" => kpNumberFieldAdelicProjection D
open Langlands.Global.HeckeEulerProduct (inverseEulerProduct)
open scoped NumberField

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable [CompactSpace (AdeleQuotient K)] {ψ : AddChar (Adeles K) Circle}
  {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ}

/-- The diagonal coefficient of the Eisenstein series of a flat section. -/
def gaussDiagonalWhittaker (ψ : AddChar (Adeles K) Circle) (x : Kˣ)
    (f : (D).cocycle.Extension → ℂ) (ν : P) : ℂ :=
  letI := C.localTopology
  letI := (D).adelicTopology
  borelWhittakerCoefficient C.gaussUnipotentFamily ψ
    (kpEisensteinSeries D C.rationalLift (flatBorelFamily Pr f ν))
    (C.rationalLift (GroupScheme.GeneralLinear.diagonalMatrixUnits K ![x, 1]))

set_option maxHeartbeats 2400000 in
/-- The completed diagonal coefficient of a compact-finite section compares with
 the Gauss series on the dominant chamber, up to entire factors. -/
theorem exists_gaussDiagonalWhittaker_comparison [IsPrincipalIdealRing R[K, S]]
    (hprod : KPRankTwoEisensteinWhittakerProductAt D C.gaussFlatRationalLift ε)
    {X : R[K, S]} {φ : KPGaussSeriesCharacter K S n}
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (hφ : φ.HasAbsoluteExponent σ)
    (I : KPRankTwoGaussWhittakerInduction C S ψ (X : K) ε (fun v => localUpper D (Sum.inl v))
      (fun v => C.gaussWeylLift (Sum.inl v)) χ.val σ)
    {x : Kˣ} (hx : (X : K) = (x : K)) (B : C.GaussContinuedFamilies I.omega ψ x)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (T : KPGaussRepresentativeFamily ψ S n X)
    {Λ : ℂ → ℂ} (hΛ : (kpGaussRootCharacter n χ.val).IsCompletedLFunction Λ) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    ∃ f ∈ kpRankTwoGaussCompactSections 0 C.isOpen_liftedLevel C.isLocalHomeomorph_projection
          coefficient_pow C.rationalLift C.projection_rationalLift I.omega,
      ∃ H M : P → ℂ, Differentiable ℂ H ∧ Differentiable ℂ M ∧ M 0 ≠ 0 ∧
        ∀ ν : P, AnalyticAt ℂ Λ (1 + (n : ℂ) * kpRankTwoRootGap ν) →
          IsKPEisensteinDominant (fun i => (![σ - 1, 0] : Fin 2 → ℝ) i + (ν i).re) →
          H ν * kpRankTwoCompletedWhittaker n Λ (C.gaussDiagonalWhittaker ψ x f) ν =
            M ν * kpGaussDirichletSeriesNormTwist hζ ε⁻¹ ψ X φ T χ (kpRankTwoRootGap ν) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  obtain ⟨μ, hμ, hmass⟩ := exists_kpGaussSelfDualHaar ψ S hψ
  obtain ⟨F, htest, hInf, haway, hF, hf, hsph⟩ := C.exists_gaussWhittakerTestTensor I B.k B.e B.diag
    (fun p => B.f p (B.e p)) (fun p => (B.flat p).1 _)
  have hne (p : InfinitePlace K) : F (.inr p) ≠ 0 := by
    rw [hInf p]
    exact C.gaussComplexTestVector_ne_zero ε p (B.nonzero p)
  obtain ⟨κ, hκ, hcoef⟩ := C.exists_gaussWhittakerProduct hprod I hψ μ hμ hF htest hf haway hsph hne
  have hsection := C.gaussWhittakerTorusSum_mem_kpEisensteinSections I hF haway hf
  have hcompact := C.isInfiniteSubgroupFinite_gaussWhittakerTorusSum hF
    (fun p => ⟨_, hInf p, B.compact p⟩) I.levels.tameAway haway
  obtain ⟨H, hH, hEuler⟩ := exists_kpRankTwoGaussEulerNormalizer χ.property hφ hΛ
  let c := finiteGaussExpansionConstant S n I.levelIdeal μ
  have hc : c ≠ 0 := C.finiteGaussExpansionConstant_ne_zero I μ hmass
  refine ⟨C.gaussWhittakerTorusSum F, ⟨hsection, hcompact⟩, H, fun ν => κ * (c * B.factor ν), hH,
    (B.differentiable_factor.const_mul c).const_mul κ,
    mul_ne_zero hκ (mul_ne_zero hc B.factor_zero_ne_zero), ?_⟩
  intro ν hΛν hdom
  have h32 : (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re := by
    have hd := hdom 0 1 rfl
    change 1 < (σ - 1 + (ν 0).re) - (0 + (ν 1).re) at hd
    change (3 : ℝ) / 2 < σ + (ν 0 - ν 1).re
    rw [Complex.sub_re]
    linarith
  have he := hEuler ν (show 1 < σ + (kpRankTwoRootGap ν).re by linarith) hΛν
  have hJ := C.gaussContinuedJacquetSum_eq_normTwist χ hφ I hx B ν hF htest hf hInf hψ μ hμ T h32
  have he' := eq_inv_of_mul_eq_one_left he
  unfold kpRankTwoCompletedWhittaker gaussDiagonalWhittaker
  rw [hcoef ν hdom x, ← mul_assoc, he', mul_left_comm, hJ]
  simp only [c, mul_assoc]

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
