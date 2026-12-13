import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatJacquetSum
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization

/-! # The Jacquet comparison with continued complex factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (InfinitePlace IsTotallyComplex)
open KTheory _root_.MeasureTheory
open Langlands.Global (Adeles FinitePlace HeckeCharacter)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection)
open KPRankTwoGaussExpansion
open Langlands.Archimedean
open Langlands.Global.HeckeEulerProduct (inverseEulerProduct)
open scoped Classical NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)
local notation "y" => C.gaussRationalDiagonalComponents
local notation "w₀" => C.gaussWeylLift

/-- Flat sections finite under the complex compact groups at the starting parameters,
with entire continuations of their scaled Jacquet integrals. -/
structure GaussContinuedFamilies (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : Kˣ) where
  k : InfinitePlace K → Fin 2 → ℤ
  e : InfinitePlace K → P
  f : InfinitePlace K → P → G → ℂ
  diag : ∀ (p : InfinitePlace K) (d : Fin 2 → ℂˣ),
    (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k p i) (e p i) (d i)
  flat : ∀ p, IsKPComplexFlatFamily (k p) (f p)
  compact : ∀ p, f p (e p) ∈ kFiniteVectors (Whittaker.rightTranslation ℂ G) (unitaryCompact ℂ 2)
  nonzero : ∀ p, f p (e p) ≠ 0
  value : InfinitePlace K → P → ℂ
  entire : ∀ p, Differentiable ℂ (value p)
  ne : ∀ p, value p (e p) ≠ 0
  agrees : ∀ p, ∀ t ∈ kpComplexDominantRegion 2, value p t =
    kpRankTwoGaussComplexJacquetIntegral volume
      (gaussAdelicComplexPhase p ψ (gaussComplexRationalUnit p X)) (f p t)

variable {ψ : AddChar (Adeles K) Circle} {X : Kˣ} {ω : kpPowerCenterPreimage C.datum 0 →* ℂˣ}

namespace GaussContinuedFamilies

variable {C}

/-- Product of the entire continuations, translated to deformation coordinates. -/
def factor (B : C.GaussContinuedFamilies ω ψ X) (ν : P) : ℂ :=
  ∏ p : InfinitePlace K, B.value p (B.e p + ν)

theorem differentiable_factor (B : C.GaussContinuedFamilies ω ψ X) :
    Differentiable ℂ B.factor := by
  let g (p : InfinitePlace K) (ν : P) := B.value p (B.e p + ν)
  intro ν
  exact (HasFDerivAt.finsetProd (g := g) (u := Finset.univ) (g' := fun p => fderiv ℂ (g p) ν)
    fun p _ => ((B.entire p).comp (differentiable_id.const_add (B.e p)) ν).hasFDerivAt).differentiableAt

theorem factor_zero_ne_zero (B : C.GaussContinuedFamilies ω ψ X) : B.factor 0 ≠ 0 := by
  unfold factor
  simp only [add_zero]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => B.ne p

end GaussContinuedFamilies

variable {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ} {χ : HeckeCharacter K} {a : K}
local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ a ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

/-- The gap in each complex inducing parameter equals the global gap. -/
theorem gaussContinuedFamilies_dominant (I : InductionData)
    (B : C.GaussContinuedFamilies I.omega ψ X) (ν : P)
    (h : 1 < σ + (kpRankTwoRootGap ν).re) (p : InfinitePlace K) :
    B.e p + ν ∈ kpComplexDominantRegion 2 := by
  obtain ⟨d, hd, _, hexp⟩ := kpComplexPlaceRootWeights D 0 (IsTotallyComplex.isComplex p)
    coefficient_pow (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)
    I.omega (B.k p) (B.e p) (B.diag p) 0 1 _ I.rootCharacter
  have hreal := kpComplexRootExponent_re D 0 (IsTotallyComplex.isComplex p) I.exponent
    (by decide : (0 : Fin 2) ≠ 1) I.rootCharacter hd
  rw [hexp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hreal
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0) hreal
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  change (B.e p 0 - B.e p 1).re = σ - 1 - 0 at he
  change 1 < σ + (ν 0 - ν 1).re at h
  simp only [Pi.add_apply, Complex.add_re, Complex.sub_re] at he h ⊢
  linarith

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "Q" => (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 C.rationalLift

private theorem cancel_continued_weights {ι : Type*} (A B J : ι → ℂ) (W : ℂˣ) (z c g r : ℂ)
    (hA : ∀ i, A i = B i * W * z) (hB : r * (∑' i, B i * J i) = c * (W : ℂ)⁻¹ * g) :
    r * (∑' i, A i * J i) = c * z * g := by
  have he : (∑' i, A i * J i) = (∑' i, B i * J i) * ((W : ℂ) * z) := by
    rw [← tsum_mul_right]
    exact tsum_congr fun i => by rw [hA]; ring
  rw [he, ← mul_assoc, hB]
  field_simp

set_option maxHeartbeats 1800000 in
/-- In the half-plane of absolute Gauss convergence the weighted Jacquet sum uses the
entire continuations of the complex integrals, including for compact-finite data. -/
theorem gaussContinuedJacquetSum_eq_normTwist
    [IsPrincipalIdealRing R[K, S]] {X : R[K, S]} {φ : KPGaussSeriesCharacter K S n}
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (hφ : φ.HasAbsoluteExponent σ)
    (I : KPRankTwoGaussWhittakerInduction C S ψ (X : K) ε (fun v => localUpper D (Sum.inl v))
      (fun v => C.gaussWeylLift (Sum.inl v)) χ.val σ)
    {x : Kˣ} (hx : (X : K) = (x : K)) (B : C.GaussContinuedFamilies I.omega ψ x)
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
    exact Function.ne_iff.mp (C.gaussComplexTestVector_ne_zero ε p (B.nonzero p))
  let A := C.gaussWhittakerFlatSectionData I ν hF htest hf hne
  let _ := C.localTopologicalGroup
  let ωStar := C.gaussShiftedOmegaStar I.omegaStar ν
  let t : Fin 2 → Kˣ := ![x, 1]
  have ht : (X : K) = (t 0 : K) / (t 1 : K) := hx.trans (div_one _).symm
  obtain ⟨W, hW⟩ := C.exists_gaussInfiniteWeight ωStar t
  have hfin := C.gaussFlatFiniteWhittakerCoefficient_eq_normTwist χ hφ I ν hF htest hf hne
    hψ μ hμ t ht W hW T h32
  obtain ⟨hle, hStar⟩ := (C.gaussShiftedOmegaStar_isExtension I ν).1
  have hε (b : rootsOfUnity n K) (hb : inl (D).cocycle b ∈ H) : ωStar ⟨_, hb⟩ = ε b := by
    have hω := IsKPEisensteinCharacter.twist D 0 C.isOpen_liftedLevel C.isLocalHomeomorph_projection
      C.projection_rationalLift I.isWhittakerCharacter.2.1 ν
    exact (hStar.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 b⟩).trans (hω.2.1 b)
  unfold gaussFlatJacquetSum
  refine cancel_continued_weights (ι := Q) _ (fun q => infWeight D A y q.out)
    (fun q => ∏' v, jacquetFactor D A ψ μ y t q.out v) W _ _ _ _ (fun q => ?_) hfin
  change _ = (∏ p : InfinitePlace K, kpRankTwoWhittakerLocalWeight D S HB ωStar (.inr p)
    (y q.out (.inr p))) * (W : ℂ) * B.factor ν
  rw [hW, GaussContinuedFamilies.factor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  let : MeasurableSpace p.Completion := borel _
  have : BorelSpace p.Completion := ⟨rfl⟩
  have hdom := C.gaussContinuedFamilies_dominant I B ν (by linarith) p
  rw [B.agrees p _ hdom, show (t 0 : K) / (t 1 : K) = (x : K) from div_one _,
    C.gaussFlatLocalTensorFactor_complex ε p (B.flat p) (B.e p) ν F (hInf p)]
  exact C.gaussComplexJacquetIntegral_eq_expansionFactors S HB ωStar ε hε I.omega ν hle
    (MonoidHom.ext hStar.2.1) y C.coverMap_gaussRationalDiagonalComponents p (B.k p) (B.e p)
    (B.diag p) _ volume (localUpper D (.inr p)) (fun z => C.projection_gaussLocalUpper _ _)
    ((B.flat p).1 _) _ (C.gaussComplexCoverEquiv_gaussWeylLift p) q.out x

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
