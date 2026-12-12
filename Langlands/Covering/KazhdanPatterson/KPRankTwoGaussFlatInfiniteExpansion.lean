import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatSectionData
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussArithmeticComplex
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexSections

/-! # Infinite Jacquet products for the flat Gauss tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (InfinitePlace IsTotallyComplex)
open KTheory _root_.MeasureTheory
open Langlands.Global (Adeles FinitePlace HeckeCharacter)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection)
open KPRankTwoGaussExpansion
open KPRankTwoGaussFactor (mapPlaceUnit)
open scoped Classical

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
local notation "ec[" p "]" => NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
  (IsTotallyComplex.isComplex p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (C.gaussComplexAdelicPlaceLift p) (C.gaussComplexAdelicPlaceLift_projection p)
local notation "y" => C.gaussRationalDiagonalComponents
local notation "w₀" => C.gaussWeylLift

/-- The polar parameters and flat test families for the scaled Whittaker phases at infinity. -/
structure GaussComplexFamilies (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X : Kˣ) where
  k : InfinitePlace K → Fin 2 → ℤ
  e : InfinitePlace K → P
  f : InfinitePlace K → P → G → ℂ
  diag : ∀ (p : InfinitePlace K) (d : Fin 2 → ℂˣ),
    (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k p i) (e p i) (d i)
  flat : ∀ p, IsKPComplexFlatFamily (k p) (f p)
  nonzero : ∀ p s, f p s ≠ 0
  integral : ∀ p, let phase := gaussAdelicComplexPhase p ψ (gaussComplexRationalUnit p X)
    Differentiable ℂ (fun ν : P => kpRankTwoGaussComplexJacquetIntegral volume phase (f p (e p + ν))) ∧
      kpRankTwoGaussComplexJacquetIntegral volume phase (f p (e p)) ≠ 0

variable {ψ : AddChar (Adeles K) Circle} {X : Kˣ} {ω : kpPowerCenterPreimage C.datum 0 →* ℂˣ}

theorem nonempty_gaussComplexFamilies
    (hω : letI := C.localTopology; letI := (D).adelicTopology; Continuous ω)
    (hψ : Continuous ψ) (X : Kˣ) : Nonempty (C.GaussComplexFamilies ω ψ X) := by
  choose k e f hd hf hn hi using fun p => C.exists_gaussComplexFlatFamily ω hω p volume ψ hψ
    (gaussComplexRationalUnit p X)
  exact ⟨⟨k, e, f, hd, hf, hn, hi⟩⟩

variable {C}

/-- Product of complex Jacquet integrals in standard coordinates. -/
def GaussComplexFamilies.factor (B : C.GaussComplexFamilies ω ψ X) (ν : P) : ℂ :=
  ∏ p : InfinitePlace K, kpRankTwoGaussComplexJacquetIntegral volume
    (gaussAdelicComplexPhase p ψ (gaussComplexRationalUnit p X)) (B.f p (B.e p + ν))

theorem GaussComplexFamilies.differentiable_factor (B : C.GaussComplexFamilies ω ψ X) :
    Differentiable ℂ B.factor := by
  let g (p : InfinitePlace K) (ν : P) := kpRankTwoGaussComplexJacquetIntegral volume
    (gaussAdelicComplexPhase p ψ (gaussComplexRationalUnit p X)) (B.f p (B.e p + ν))
  intro ν
  exact (HasFDerivAt.finsetProd (g := g) (u := Finset.univ) (g' := fun p => fderiv ℂ (g p) ν)
    fun p _ => ((B.integral p).1 ν).hasFDerivAt).differentiableAt

theorem GaussComplexFamilies.factor_zero_ne_zero (B : C.GaussComplexFamilies ω ψ X) :
    B.factor 0 ≠ 0 := by
  unfold GaussComplexFamilies.factor
  simp only [add_zero]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => (B.integral p).2

variable (C)

/-- The complex measure in completion coordinates. -/
def gaussComplexMeasure (p : InfinitePlace K) : @Measure p.Completion (borel _) :=
  letI : MeasurableSpace p.Completion := borel _
  (volume : Measure ℂ).map ec[p].symm

omit [NumberField K] in
theorem gaussComplexMeasure_isAddHaarMeasure (p : InfinitePlace K) :
    letI : MeasurableSpace p.Completion := borel _
    (gaussComplexMeasure p).IsAddHaarMeasure := by
  let : MeasurableSpace p.Completion := borel _
  have : BorelSpace p.Completion := ⟨rfl⟩
  let e := NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex p)
  exact ec[p].symm.toAddEquiv.isAddHaarMeasure_map volume e.symm.continuous e.continuous

set_option maxHeartbeats 600000 in
/-- Each Weyl conjugate is in the inducing torus at infinity. The product of its weights
and the Jacobians is therefore a unit. -/
theorem exists_gaussInfiniteWeight (ωStar : H →* ℂˣ) (t : Fin 2 → Kˣ) :
    ∃ W : ℂˣ, (W : ℂ) = ∏ p : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight D S HB ωStar (.inr p)
        (w₀ (.inr p) * y t (.inr p) * (w₀ (.inr p))⁻¹) *
          ((p ((t 0 : K) / (t 1 : K)) ^ p.mult : ℝ) : ℂ) := by
  refine ⟨Units.mk0 _ ?_, rfl⟩
  refine Finset.prod_ne_zero_iff.mpr fun p _ => mul_ne_zero ?_ ?_
  · apply (weight_ne_zero_iff D S HB ωStar).mpr
    refine (mem_localTorus_iff D S (.inr p) _).mpr
      ⟨(fun i => mapPlaceUnit (.inr p) (t i)) ∘ Fin.revPerm, mem_coordinates_inr S p _, ?_⟩
    rw [map_mul, map_mul, map_inv, C.projection_gaussWeylLift,
      projection_y hζ C.hc C.ρ C.hJ C.split C.split_right C.hcoeff torusQuotientProjection_injective
        y C.coverMap_gaussRationalDiagonalComponents t (.inr p), weyl_conj_diag]
  · exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (p.pos_iff.mpr
      (div_ne_zero (t 0).ne_zero (t 1).ne_zero)).ne')

variable {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ} {χ : HeckeCharacter K} {a : K}
local notation "InductionData" => KPRankTwoGaussWhittakerInduction C S ψ a ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

set_option maxHeartbeats 1200000 in
/-- The deformed infinite Jacquet product separates into the rational torus weight, the
Weyl weight with Jacobians, and the entire factor independent of the summation index. -/
theorem gaussFlatInfiniteJacquetProduct (I : InductionData)
    (B : C.GaussComplexFamilies I.omega ψ X) (F : ∀ v : V, E[v] → ℂ)
    (hF : ∀ p, F (.inr p) = C.gaussComplexTestVector ε p (B.f p (B.e p))) (ν : P) :
    let ωStar := C.gaussShiftedOmegaStar I.omegaStar ν
    let t : Fin 2 → Kˣ := ![X, 1]
    ∃ W : ℂˣ, ((W : ℂ) = ∏ p : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight D S HB ωStar (.inr p)
        (w₀ (.inr p) * y t (.inr p) * (w₀ (.inr p))⁻¹) *
          ((p ((t 0 : K) / (t 1 : K)) ^ p.mult : ℝ) : ℂ)) ∧
    ∀ γ : Fin 2 → Kˣ, (∏ p : InfinitePlace K,
      letI : MeasurableSpace (placeCompletion K (.inr p)) := borel _
      kpRankTwoWhittakerLocalJacquetIntegral (localUpper D (.inr p))
        (ψ.compAddMonoidHom (kpAdeleSingle (.inr p))) (gaussComplexMeasure p)
        (kpFlatLocalTensorFactor D F ν (.inr p)) (y γ (.inr p)) (w₀ (.inr p)) (y t (.inr p))) =
      (∏ p : InfinitePlace K, kpRankTwoWhittakerLocalWeight D S HB ωStar (.inr p) (y γ (.inr p))) *
        (W : ℂ) * B.factor ν := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let ωStar := C.gaussShiftedOmegaStar I.omegaStar ν
  let t : Fin 2 → Kˣ := ![X, 1]
  obtain ⟨W, hW⟩ := C.exists_gaussInfiniteWeight ωStar t
  refine ⟨W, hW, ?_⟩
  intro γ
  obtain ⟨hle, hStar⟩ := (C.gaussShiftedOmegaStar_isExtension I ν).1
  have hε (b : rootsOfUnity n K) (hb : inl (D).cocycle b ∈ H) : ωStar ⟨_, hb⟩ = ε b := by
    have hω := IsKPEisensteinCharacter.twist D 0 C.isOpen_liftedLevel C.isLocalHomeomorph_projection
      C.projection_rationalLift I.isWhittakerCharacter.2.1 ν
    exact (hStar.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 b⟩).trans (hω.2.1 b)
  rw [hW, GaussComplexFamilies.factor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  let : MeasurableSpace p.Completion := borel _
  have : BorelSpace p.Completion := ⟨rfl⟩
  have ht : (t 0 : K) / (t 1 : K) = (X : K) := div_one _
  rw [ht, C.gaussFlatLocalTensorFactor_complex ε p (B.flat p) (B.e p) ν F (hF p)]
  exact C.gaussComplexJacquetIntegral_eq_expansionFactors S HB ωStar ε hε I.omega ν hle
    (MonoidHom.ext hStar.2.1) y C.coverMap_gaussRationalDiagonalComponents p (B.k p) (B.e p)
    (B.diag p) _ volume (localUpper D (.inr p)) (fun x => C.projection_gaussLocalUpper _ _)
    ((B.flat p).1 _) _ (C.gaussComplexCoverEquiv_gaussWeylLift p) γ X

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
