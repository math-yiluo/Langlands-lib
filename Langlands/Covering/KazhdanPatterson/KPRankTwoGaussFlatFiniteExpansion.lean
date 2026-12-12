import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFlatSectionData
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussMeasuredExpansion
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussEulerNormalizer
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussFiniteFactor
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRootLocalCharacter

/-! # The finite Gauss expansion of the flat Whittaker tensor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex)
open KTheory Filter WeilHilbertSymbol
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussExpansion
open scoped Classical NumberField

attribute [local instance] trivialCoefficientAction placeValuativeRel placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "Pr" => kpNumberFieldAdelicProjection D
local notation "H" => kpRankTwoWhittakerAdelicTorus D S
local notation "HB" => C.gaussAdelicTorus_le_borel (S := S)
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- Rational splitting with its projection law, for the Whittaker coefficient of the flat tensor. -/
def gaussFlatRationalLift :
  {lift : RationalGL K 2 →* (D).cocycle.Extension //
    ∀ γ, Pr (lift γ) = AdelicGL.rational K 2 γ} :=
  ⟨C.rationalLift, C.projection_rationalLift⟩

variable {ψ : AddChar (Adeles K) Circle} {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ}

local notation "InductionData[" X ", " χ "]" => KPRankTwoGaussWhittakerInduction C S ψ X ε
  (fun v => localUpper D (Sum.inl v)) (fun v => C.gaussWeylLift (Sum.inl v)) χ σ

set_option maxHeartbeats 650000 in
/-- The root-power character of the flat tensor is the norm twist of the original root character. -/
theorem gaussFlatRootPowerHeckeCharacter {X : K} {χ : HeckeCharacter K}
    (I : InductionData[X, χ]) (ν : P) :
    IsKPRootPowerHeckeCharacter D 0 (kpEisensteinTwist D 0 ν I.omega) 0 1
      (kpRankTwoGaussShiftedRootCharacter n χ ν) := by
  intro x m m' hm hm' hp
  have hw := kpRootPowerLift_eq_kpAdelicCorootLift hζ 0 C.hc C.ρ C.hJ C.split C.split_right
    C.hcoeff (by decide : (0 : Fin 2) ≠ 1) x
  change Pr m = kpCorootMatrix 0 1 x at hm
  change Pr m' = kpSignMatrix K 0 at hm'
  rw [← hm, ← hm', kpRootPowerLift_eq D coefficient_pow_eq_one] at hw
  let a : kpPowerCenterPreimage D 0 := ⟨_, hp⟩
  have ha : a = kpAdelicPowerCoroot D 0 (by decide : (0 : Fin 2) ≠ 1) x := Subtype.ext hw
  change (kpGaussRootCharacter n χ).onIdeles x *
    HeckeCharacter.normPower K ((n : ℂ) * (ν 0 - ν 1)) (ideleClassMap K x) =
      kpEisensteinTwist D 0 ν I.omega a
  rw [I.rootCharacter x m m' hm hm' hp]
  change I.omega a * HeckeCharacter.normPower K ((n : ℂ) * (ν 0 - ν 1)) (ideleClassMap K x) = _
  rw [ha, kpEisensteinTwist_powerCoroot]

variable [IsPrincipalIdealRing R[K, S]]

/-- The finite scalar in the Gauss expression is nonzero for positive integer-ring mass. -/
theorem finiteGaussExpansionConstant_ne_zero {X : K} {χ : HeckeCharacter K}
    (I : InductionData[X, χ])
    (μ : ∀ v : FinitePlace K, @MeasureTheory.Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : 0 < kpGaussFiniteIntegerMass S μ) :
    KPRankTwoGaussExpansion.finiteGaussExpansionConstant S n I.levelIdeal μ ≠ 0 := by
  let _ := C.localTopology
  obtain ⟨hle, _⟩ := I.isExtension.1
  obtain ⟨hindex, hne⟩ := relIndex_rationalPowerCenter hζ C.hc C.ρ C.hJ C.split C.split_right
    C.hcoeff torusQuotientProjection_injective (S := S) inferInstance I.levels.tameAway hle
  have hi : ((kpGaussModulusUnits S n).index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hindex ▸ hne)
  have hnorm : (Ideal.absNorm I.levelIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => I.levelIdeal_ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  exact mul_ne_zero (mul_ne_zero hi (inv_ne_zero hnorm)) (Complex.ofReal_ne_zero.mpr hμ.ne')

set_option maxHeartbeats 1600000 in
/-- The finite Whittaker expression for the flat tensor is the Gauss norm series at the
root gap, multiplied by the finite expansion scalar and the reciprocal infinite Weyl weight. -/
theorem gaussFlatFiniteWhittakerCoefficient_eq_normTwist
    {X : R[K, S]} {φ : KPGaussSeriesCharacter K S n}
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (hφ : φ.HasAbsoluteExponent σ)
    (I : InductionData[(X : K), χ.val]) {F : ∀ v : V, E[v] → ℂ} (ν : P)
    (hF : (D).IsGenuineLocalFactors ε F)
    (htest : letI := C.localTopology
      IsKPRankTwoWhittakerTestFamily D C.gaussUnipotentFamily I.levels
        (fun v => C.gaussWeylLift (.inl v.val)) F)
    (hf : letI := C.localTopology; letI := (D).adelicTopology
      (D).restrictedTensor F ∈ borelInducedFunctions Pr C.gaussUnipotentFamily H HB I.omegaStar)
    (hne : ∀ p : NumberField.InfinitePlace K, ∃ z, F (.inr p) z ≠ 0)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @MeasureTheory.Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (t : Fin 2 → Kˣ) (hX : (X : K) = (t 0 : K) / (t 1 : K))
    (W : ℂˣ) (hW : (W : ℂ) = ∏ w : NumberField.InfinitePlace K,
      kpRankTwoWhittakerLocalWeight D S HB (C.gaussShiftedOmegaStar I.omegaStar ν) (.inr w)
        (C.gaussWeylLift (.inr w) * C.gaussRationalDiagonalComponents t (.inr w) *
          (C.gaussWeylLift (.inr w))⁻¹) * ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ))
    (T : KPGaussRepresentativeFamily ψ S n X)
    (h32 : (3 : ℝ) / 2 < σ + (kpRankTwoRootGap ν).re) :
    let A := C.gaussWhittakerFlatSectionData I ν hF htest hf hne
    kpRankTwoFiniteWhittakerCoefficient D C.gaussFlatRationalLift (kpRankTwoGaussShiftedRootCharacter n χ.val ν)
        (infWeight D A C.gaussRationalDiagonalComponents)
        (jacquetFactor D A ψ μ C.gaussRationalDiagonalComponents t) =
      KPRankTwoGaussExpansion.finiteGaussExpansionConstant S n I.levelIdeal μ * (W : ℂ)⁻¹ *
        kpGaussDirichletSeriesNormTwist hζ ε⁻¹ ψ X φ T χ (kpRankTwoRootGap ν) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  let A := C.gaussWhittakerFlatSectionData I ν hF htest hf hne
  let y := C.gaussRationalDiagonalComponents
  let s := kpRankTwoRootGap ν
  let χs := φ.twistedHeckeExtension χ s
  obtain ⟨hle, hStar⟩ := (C.gaussShiftedOmegaStar_isExtension I ν).1
  have hrel : IsRootPowerRelation (φ.normTwist s) (kpRankTwoGaussShiftedRootCharacter n χ.val ν) := by
    rw [kpRankTwoGaussShiftedRootCharacter_eq]
    exact KPGaussSeriesCharacter.IsHeckeExtension.rootLocalValue χs.property
  let data : ArithData D A := {
    ω := kpEisensteinTwist D 0 ν I.omega
    hle := hle
    hext := hStar.2.1
    χ := kpRankTwoGaussShiftedRootCharacter n χ.val ν
    hχ := C.gaussFlatRootPowerHeckeCharacter I ν
    φ := φ.normTwist s
    hφ := hrel
    σφ := σ + s.re
    hσ := hφ.normTwist s
    hσ1 := by linarith }
  have htestν := C.gaussFlatWhittakerTestFamily I.levels ν htest
  have hHaar (v : FinitePlace K) : letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      (μ v).IsAddHaarMeasure := (hμ v).1
  have hjac := jacquetFactor_of_mem_S hζ C.hc C.ρ C.hJ C.split C.split_right C.hcoeff torusQuotientProjection_injective
    A ψ μ y t C.gaussUnipotentFamily I.levelIdeal_ne_bot I.mem_iff_levelIdeal_le
    I.mem_idealAt_iff I.principalUnitPower (fun v => (htestν.2.2 v).2.2)
    (fun v => (htestν.2.2 v).2.1) (fun v x hx => ((I.kubota v).1 x hx).1)
    hHaar C.coverMap_gaussRationalDiagonalComponents
  rw [kpGaussDirichletSeriesNormTwist_eq]
  exact finiteWhittakerCoefficient_eq_gaussSeries_of_gaussArgument
    hζ C.hc C.ρ C.hJ C.split C.split_right C.hcoeff torusQuotientProjection_injective A ψ μ y t data hψ hμ
    I.levelIdeal_ne_bot I.mem_iff_levelIdeal_le hjac C.coverMap_gaussRationalDiagonalComponents
    hStar.1 hStar.2.2 inferInstance (fun w => C.gaussWeylLift (.inr w))
    (fun w => C.projection_gaussWeylLift (.inr w)) W hW X hX I.argument T h32 χs

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
