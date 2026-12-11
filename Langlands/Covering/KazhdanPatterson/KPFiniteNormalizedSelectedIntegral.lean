import Langlands.Covering.KazhdanPatterson.KPCanonicalFlatScalarContinuation
import Langlands.Covering.KazhdanPatterson.KPFiniteSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPFiniteTwistedTateDenominators
import Langlands.Covering.KazhdanPatterson.KPRankOneComposite

/-! # The finite normalized value of a selected local factor -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open IsDedekindDomain KTheory ValuativeRel _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open Langlands.Global.HeckeEulerProduct
open GeneralLinear (permutation)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K, (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker
    →* rootsOfUnity n K)
  (hcoeff : ∀ (q : NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  {J : ∀ q : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (v : FinitePlace K)

set_option hygiene false

local notation "Fᵥ" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Hᵥ" => kpFinitePlaceHilbertPairing hζ v
local notation "hnᵥ" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hAᵥ" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v
local notation "V" => (Fin (m + 1) → ℂ)
local notation "zᵥ" ν:arg => (fun k => kpFiniteHeightParameter v (ν k))
local notation "gap" i:arg ν:arg => ((n : ℂ) * (ν (Fin.castSucc i) - ν (Fin.succ i)))

private local instance (v : FinitePlace K) :
    MeasurableSpace (AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)) := borel _
private local instance (v : FinitePlace K) : MeasurableSpace (FiniteCompletion K v) := borel _

variable (B : LocalSplitData (projection Cᵥ))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
  (i : Fin m)

local notation "Qᵥ" ν:arg => KPPrincipalSeriesCharacter.unramifiedTwist hϖᵥ Cᵥ B P (zᵥ ν)
local notation "ψᵥ" ν:arg f:arg =>
  (Qᵥ ν).scalarValue hnᵥ (P.unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f)

section LocalValue

variable (μF : Measure Fᵥ) (hμF : μF.IsAddHaarMeasure) {g : (Cᵥ).Extension}
  (hg : projection Cᵥ g = permutation (m + 1) Fᵥ (simpleSwap i))
  (χ : HeckeCharacter K)

/-- The normalized finite scalar value divides the regularized continuation by the
reciprocal Tate factor at the shifted parameter. -/
def kpFiniteNormalizedScalarSimple (ν : V) (φ : (Cᵥ).Extension → ℂ) (y : (Cᵥ).Extension) : ℂ :=
  kpCanonicalScalarFamily hϖᵥ hnᵥ Hᵥ c hAᵥ hdiagᵥ μF hμF
      (kpRegularizedFamiliesExist hϖᵥ hnᵥ Hᵥ c hAᵥ hdiagᵥ μF) P hg (zᵥ ν) φ y /
    (1 - coeff χ v (gap i ν + 1))

/-- On the half-space of nonvanishing of the shifted denominator, the evaluations of
the normalized finite scalar continuation of a fixed flat section are holomorphic. -/
theorem differentiableOn_kpFiniteNormalizedScalarSimple {β : ℝ}
    (hχ : ∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    (f : letI := B.topology; (P.principalSeries hnᵥ).obj) (y : (Cᵥ).Extension) :
    letI := B.topology
    DifferentiableOn ℂ (fun ν =>
      kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B P i μF hμF hg χ ν (ψᵥ ν f) y)
      {ν : V | -1 < β + (gap i ν).re} := by
  let := B.topology
  have hz (k : Fin (m + 1)) : Differentiable ℂ (fun ν : V => ((zᵥ ν) k : ℂ)) :=
    (differentiable_kpFiniteHeightParameter v).comp (by fun_prop)
  have hnum := kpCanonicalFlatScalarContinuation hμF
    (kpRegularizedFamiliesExist hϖᵥ hnᵥ Hᵥ c hAᵥ hdiagᵥ μF) P hg f
    (fun ν : V => zᵥ ν) hz y
  have hden : Differentiable ℂ (fun ν : V => 1 - coeff χ v (gap i ν + 1)) :=
    (differentiable_const _).sub ((differentiable_coeff χ v).comp (by fun_prop))
  have hne (ν : V) (hν : ν ∈ {ν : V | -1 < β + (gap i ν).re}) :
      1 - coeff χ v (gap i ν + 1) ≠ 0 := by
    apply finiteEulerDenominator_ne_zero_of_norm_onIdeles hχ v
    change -1 < β + (gap i ν).re at hν
    rw [Complex.add_re, Complex.one_re]
    linarith
  simp only [kpFiniteNormalizedScalarSimple, div_eq_mul_inv]
  exact hnum.differentiableOn.fun_mul (hden.differentiableOn.fun_inv hne)

end LocalValue

section Selected

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "eᵥ" => kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs
local notation "Zᵥ" => kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
local notation "aPow" => (fun a : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
local notation "q" => (Sum.inl v : NumberFieldPlace K)
local notation "L" => (D₀).RestrictedLocalCovers
set_option quotPrecheck false in
local notation "E₀" => ((D₀).localCocycle q).Extension

variable {S : Finset (FinitePlace K)} (hv : v ∈ S)
  (μ : Measure (FiniteCompletion K v)) [μ.IsAddHaarMeasure]
  (a x : L) (hg : projection Cᵥ ((eᵥ) (a q))⁻¹ = permutation (m + 1) Fᵥ (simpleSwap i))
  (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
  (χ : HeckeCharacter K) (β : ℝ)

local notation "μᵥ" => kpFiniteSelectedHaar v μ
local notation "hμᵥ" => kpFiniteSelectedHaar_isAddHaarMeasure v μ

/-- On a right half-space the normalized finite scalar value agrees with the
selected simple-root integral multiplied by the quotient of Euler denominators. -/
def KPFiniteNormalizedSelectedIntegralStatement : Prop :=
  P.centralCharacter = Zᵥ ω →
  IsKPRootPowerHeckeCharacter D₀ c ω i.castSucc i.succ χ →
  (∀ t : Ideles K, ‖(χ.onIdeles t : ℂ)‖ =
    ((IdeleAbsoluteValue.full K t : ℝ≥0) : ℝ) ^ β) →
  letI := B.topology
  ∀ (f : (P.principalSeries hnᵥ).obj) (Φ : E₀ → ℂ),
    (∀ y, Φ y = P.scalarValue hnᵥ f ((eᵥ) y)) →
    ∀ (ν : V), 0 < β + (gap i ν).re →
      let ψ := kpAdjacentSelectedLocalKernel D₀ aPow S ν (simpleSwap i) a x
        (kpSelectedFiniteCoverPlace ⟨v, hv⟩) Φ
      Measurable ψ ∧ Integrable ψ μ ∧
        kpFiniteNormalizedScalarSimple hζ c hc ρ hcoeff v B P i μᵥ hμᵥ hg χ ν
          (ψᵥ ν f) ((eᵥ) (x q)) =
          (1 - coeff χ v (gap i ν)) * (∫ t, ψ t ∂μ) / (1 - coeff χ v (gap i ν + 1))

set_option maxHeartbeats 2600000 in
theorem kpFiniteNormalizedSelectedIntegral :
    KPFiniteNormalizedSelectedIntegralStatement hζ c hc ρ hcoeff hJ s hs v B P i
      hv μ a x hg ω χ β := by
  let := B.topology
  let := B.isTopologicalGroup
  intro hcenter hχ hnorm f Φ hΦ ν hν ψ
  have hroot := kpFinitePlaceFlatTwist_rootCharacter hζ c hc ρ hcoeff hJ s hs v B P
    ω hcenter ν (simpleSwap_castSucc_ne_succ i) hχ
  have hch : zᵥ ν ∈ kpUnramifiedConvergenceChamber hϖᵥ P Hᵥ c hAᵥ hdiagᵥ (simpleSwap i) := by
    intro p hp
    rw [permutationInversions_simpleSwap, Finset.mem_singleton] at hp
    subst p
    rw [hroot]
    exact norm_kpFiniteHeckeComponent_twist_uniformizer_lt_one hnorm v hν
  have hΨ (y : E₀) : kpLocalHeightCharacter D₀ ν q y * Φ y = (ψᵥ ν f) ((eᵥ) y) := by
    simpa only [MulEquiv.symm_apply_apply, hΦ] using
      ((kpFinitePlaceFlatTwist hζ c hc ρ hcoeff hJ s hs v B P ω hcenter ν).2 f ((eᵥ) y)).symm
  have hI := kpFiniteSelectedLocalIntegral D₀ aPow (⟨v, hv⟩ : S) Cᵥ hnᵥ eᵥ
    (kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs) ν i a x Φ (ψᵥ ν f) hΨ μ
  have hcont := ((Qᵥ ν).continuous_scalarValue hnᵥ
    (P.unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f)).comp
      (((continuous_const (y := (eᵥ) (a q))).mul
        (continuous_kpTransvectionPowerLift_simple Cᵥ hnᵥ B i)).mul
          (continuous_const (y := (eᵥ) (x q))))
  obtain ⟨hint, hval⟩ := kpCanonicalScalarFamily_simpleSwap_eq_integral
    hμᵥ (kpRegularizedFamiliesExist hϖᵥ hnᵥ Hᵥ c hAᵥ hdiagᵥ μᵥ) P i hg
    (zᵥ ν) hch (P.unramifiedSectionEquiv hϖᵥ hnᵥ (zᵥ ν) f) ((eᵥ) (x q))
  simp only [inv_inv] at hint hval
  refine ⟨hI.1 hcont, hI.2.1.mpr hint, ?_⟩
  rw [kpFiniteNormalizedScalarSimple, hval, hroot,
    (kpFiniteTwistedTateDenominators v χ (gap i ν)).1, ← hI.2.2]

end Selected

end Langlands.KazhdanPatterson.WeilHilbertSymbol
