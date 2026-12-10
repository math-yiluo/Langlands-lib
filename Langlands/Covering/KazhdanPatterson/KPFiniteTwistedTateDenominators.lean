import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalTwist

/-! # Finite Tate denominators in flat coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open IsDedekindDomain KTheory ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.HeckeEulerProduct
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- In the Hilbert completion the two inverse Tate factors of the finite norm twist
are the Euler denominators at the parameter and at its shift by one. -/
def KPFiniteTwistedTateDenominatorsStatement (v : FinitePlace K) (χ : HeckeCharacter K)
    (z : ℂ) : Prop :=
  let ψ := kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K z)
  let a := kpAbsoluteValueCharacter (HeightOneSpectrum.adicAbv K v).Completion
  kpInverseTateFactor (kpFiniteUniformizer v) ψ = 1 - coeff χ v z ∧
    kpInverseTateFactor (kpFiniteUniformizer v) (a * ψ) = 1 - coeff χ v (z + 1)

theorem kpFiniteTwistedTateDenominators (v : FinitePlace K) (χ : HeckeCharacter K) (z : ℂ) :
    KPFiniteTwistedTateDenominatorsStatement v χ z := by
  dsimp only [KPFiniteTwistedTateDenominatorsStatement]
  constructor
  · rw [kpFiniteHeckeComponent, kpInverseTateFactor_finiteCompletion,
      finiteTateFactor_mul_normPower, zero_add, lFactor_eq, inv_inv]
  · rw [kpInverseTateFactor_absoluteValue_finiteCompletion, finiteTateFactor_mul_normPower,
      add_comm 1 z, lFactor_eq, inv_inv]

variable {χ : HeckeCharacter K} {β : ℝ}

/-- The finite component of a norm twist is smaller than one on the uniformizer
when the twisted absolute exponent is positive. -/
theorem norm_kpFiniteHeckeComponent_twist_uniformizer_lt_one
    (hχ : ∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    (v : FinitePlace K) {z : ℂ} (hz : 0 < β + z.re) :
    ‖(kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K z)
      (kpFiniteUniformizer v) : ℂ)‖ < 1 := by
  have hψ (x : Ideles K) :
      ‖((χ * HeckeCharacter.normPower K z).onIdeles x : ℂ)‖ =
        ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ (β + z.re) := by
    have hpos := IdeleAbsoluteValue.full_pos K x
    change ‖(χ.onIdeles x : ℂ) * ((HeckeCharacter.normPower K z).onIdeles x : ℂ)‖ = _
    rw [norm_mul, hχ, HeckeCharacter.normPower_onIdeles,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_add hpos]
  change ‖((χ * HeckeCharacter.normPower K z).finiteComponent v
    (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (kpFiniteUniformizer v)) : ℂ)‖ < 1
  rw [kpFiniteUniformizer_map, norm_finiteComponent_uniformizer_of_norm_onIdeles hψ]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    (neg_neg_of_pos hz)

/-- A finite reciprocal Euler factor is nonzero when the twisted absolute exponent is positive. -/
theorem finiteEulerDenominator_ne_zero_of_norm_onIdeles
    (hχ : ∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ =
      ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β)
    (v : FinitePlace K) {z : ℂ} (hz : 0 < β + z.re) : 1 - coeff χ v z ≠ 0 := by
  have hnorm := (norm_coeff_le χ (norm_finiteComponent_uniformizer_of_norm_onIdeles hχ) v z).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
      (neg_neg_of_pos hz))
  intro he
  have hc : coeff χ v z = 1 := (sub_eq_zero.mp he).symm
  rw [hc, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

namespace WeilHilbertSymbol

variable {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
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

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Cᵥ" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Zᵥ" => kpFinitePlaceAdelicCenterCharacter hζ c hc ρ hcoeff hJ s hs v
local notation "hdiagᵥ" => kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v
local notation "hϖᵥ" => kpFiniteUniformizer_isUniformizingElement v

set_option maxHeartbeats 850000 in
/-- The local power-root character of a finite flat twist is the finite component
of the corresponding norm twist of the adelic power-root character. -/
theorem kpFinitePlaceFlatTwist_rootCharacter (B : LocalSplitData (projection Cᵥ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fᵥ)} (P : KPPrincipalSeriesCharacter Cᵥ B ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (hcenter : P.centralCharacter = Zᵥ ω)
    (ν : Fin (m + 1) → ℂ) {i j : Fin (m + 1)} (hij : i ≠ j)
    (hχ : IsKPRootPowerHeckeCharacter D₀ c ω i j χ) :
    kpUnramifiedRootCharacters hϖᵥ P (kpFinitePlaceHilbertPairing hζ v) c
        (kpFinitePlace_rootsOfUnity_pow v) hdiagᵥ (fun k => kpFiniteHeightParameter v (ν k)) i j =
      kpFiniteHeckeComponent v (χ * HeckeCharacter.normPower K (n * (ν i - ν j))) := by
  let ω' := kpEisensteinTwist D₀ c ν ω
  have ht := (kpFinitePlaceFlatTwist hζ c hc ρ hcoeff hJ s hs v B P ω hcenter ν).1
  unfold kpUnramifiedRootCharacters
  rw [ht]
  refine Eq.trans ?_ (kpFinitePlaceAdelicPowerRootCharacter_twist_eq_finiteHeckeComponent
    hζ c hc ρ hJ s hs hcoeff v ω ν hij hχ)
  apply MonoidHom.ext
  intro a
  exact kpFinitePlaceAdelicCenterCharacter_rootPower hζ c hc ρ hcoeff hJ s hs v ω' i j hij a

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
