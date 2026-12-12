import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedTensorIntegral
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalContinuation
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalNumerators
import Langlands.Covering.KazhdanPatterson.KPCompletedSphericalBridge

/-! # Product of the selected local continuations for a simple reflection -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NumberField (InfinitePlace)
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicCoordinateExhaustion Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean _root_.MeasureTheory
open scoped Classical RestrictedProduct NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (q : FinitePlace K) : MeasurableSpace (FiniteCompletion K q) := borel _

set_option quotPrecheck false in
local notation "R" => {v : InfinitePlace K // v.IsReal}
set_option quotPrecheck false in
local notation "C" => {v : InfinitePlace K // v.IsComplex}
local notation "P" S:arg => kpSelectedCoverPlaces S

/-- The complementary denominator is the product over the selected cover places. -/
theorem kpSelectedRootDenominator_prod (χ : HeckeCharacter K) (dR : R → RealCharacterData)
    (dC : C → ComplexCharacterData) (S : Finset (FinitePlace K)) (z : ℂ) :
    (∏ q : P S, kpSelectedRootDenominator χ dR dC z q.val) =
      kpSphericalComplementDenominator χ dR dC S z := by
  let e : R ⊕ C ≃ InfinitePlace K :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
      fun _ => InfinitePlace.not_isReal_iff_isComplex.symm)).trans (Equiv.sumCompl _)
  rw [← (kpSelectedCoverIndexEquiv S).symm.prod_comp, Fintype.prod_sum_type]
  change (∏ v : InfinitePlace K, kpSelectedRootDenominator χ dR dC z (.inr v)) *
    (∏ v : S, (1 - HeckeEulerProduct.coeff χ v.val z)) = _
  rw [← e.prod_comp, Fintype.prod_sum_type,
    Finset.prod_coe_sort S (fun v => 1 - HeckeEulerProduct.coeff χ v z),
    kpSphericalComplementDenominator]
  congr 1
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by simp [e, kpSelectedRootDenominator, v.property]
  · exact Finset.prod_congr rfl fun v _ => by
      simp [e, kpSelectedRootDenominator, InfinitePlace.not_isReal_iff_isComplex.mpr v.property]

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "L" => D.RestrictedLocalCovers
local notation "V" => (Fin r → ℂ)
set_option quotPrecheck false in
local notation "E₀" q:arg => (D.localCocycle q).Extension
local notation "I(" w ")" => permutationInversions r w⁻¹
local notation "gap(" i "," j ")" => (fun ν : V => (n : ℂ) * (ν i - ν j))

/-- A tensor expansion with selected local continuations gives a holomorphic
product and identifies it with the complementary denominator ratio times the
selected integral in the region of convergence. -/
def KPAdjacentSelectedProductStatement : Prop :=
  ∀ (S : Finset (FinitePlace K)) (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
    (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  ∀ (χ : HeckeCharacter K) (dR : R → RealCharacterData) (dC : C → ComplexCharacterData) (β : ℝ),
    (∀ x : Ideles K, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ β) →
    (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) →
    (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) →
    ∀ (s : Finset (∀ q : P S, E₀ q.val)) (c : (∀ q : P S, E₀ q.val) → ℂ)
      (f : E → ℂ) (e : (∀ q : P S, E₀ q.val) → ∀ q : P S, E₀ q.val → ℂ)
      (Φ : ∀ q, E₀ q → ℂ),
    (∀ q ∉ P S, Φ q 1 = 1) →
    (∀ z : L, f (D.coverMap z) =
      (∑ k ∈ s, c k * ∏ q : P S, e k q (z q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (z q.val)) →
    ∀ (a : L) (F : (∀ q : P S, E₀ q.val) → ∀ q : P S, V → E₀ q.val → ℂ),
      (∀ k ∈ s, ∀ q : P S, IsKPSelectedLocalContinuation
        (kpSelectedProductHaar S μloc (kpSelectedCoverIndex S q))
        gap(i, j) β (fun z => kpSelectedRootDenominator χ dR dC z q.val) (F k q)
        (fun x : L => x q.val) (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x q (e k q))) →
      ∀ x : L,
        let H (ν : V) := ∑ k ∈ s, c k * ∏ q : P S, F k q ν (x q.val)
        DifferentiableOn ℂ H {ν | -1 < β + (gap(i, j) ν).re} ∧
        ∀ ν : V, 0 < β + (gap(i, j) ν).re → ∃ J : ℂ,
          (∫ y in integralOutside I(w) S, kpIntertwiningSelectedFactor D hA (P S) f ν w a x y
              ∂(Measure.pi fun _ : I(w) => μ)) = (kpSelectedPlaceCovolume K : ℂ)⁻¹ * J ∧
          H ν = (kpSphericalComplementDenominator χ dR dC S (gap(i, j) ν) /
            kpSphericalComplementDenominator χ dR dC S (gap(i, j) ν + 1)) * J

set_option maxHeartbeats 950000 in
theorem kpAdjacentSelectedProduct : KPAdjacentSelectedProductStatement D hA := by
  intro S μ hμ μloc hhaar hμloc i j hij w χ dR dC β hχ hdR hdC s c f e Φ hΦ hf a F hF x H
  refine ⟨?_, fun ν hν => ?_⟩
  · refine DifferentiableOn.fun_sum fun k hk => ?_
    have hhol (T : Finset (P S)) :
        DifferentiableOn ℂ (fun ν => ∏ q ∈ T, F k q ν (x q.val))
          {ν | -1 < β + (gap(i, j) ν).re} := by
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using differentiableOn_const (c := (1 : ℂ))
      | @insert q T hq ih =>
        simp only [Finset.prod_insert hq]
        exact ((hF k hk q).1 (x q.val)).mul ih
    exact (hhol Finset.univ).const_mul _
  let z := gap(i, j) ν
  let Jq (k : ∀ q : P S, E₀ q.val) (q : P S) :=
    ∫ t, kpAdjacentSelectedLocalKernel D hA S ν w a x q (e k q) t
      ∂(kpSelectedProductHaar S μloc (kpSelectedCoverIndex S q))
  let J := ∑ k ∈ s, c k * ∏ q : P S, Jq k q
  let Q := kpSphericalComplementDenominator χ dR dC S
  let Qq (q : P S) (z : ℂ) := kpSelectedRootDenominator χ dR dC z q.val
  have hQ (z : ℂ) : (∏ q : P S, Qq q z) = Q z := kpSelectedRootDenominator_prod χ dR dC S z
  have hQne : Q (z + 1) ≠ 0 :=
    kpSphericalComplementDenominator_ne_zero_of_norm_onIdeles hχ hdR hdC S (by
      change 0 < β + z.re at hν
      simp only [Complex.add_re, Complex.one_re]
      linarith)
  have hloc (k) (hk : k ∈ s) (q : P S) :
      Qq q (z + 1) * F k q ν (x q.val) = Qq q z * Jq k q :=
    (hF k hk q).2 ν hν x |>.2.2
  have hprod (k) (hk : k ∈ s) :
      Q (z + 1) * (∏ q : P S, F k q ν (x q.val)) = Q z * ∏ q : P S, Jq k q := by
    rw [← hQ (z + 1), ← hQ z, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => hloc k hk q
  refine ⟨J, ?_, ?_⟩
  · exact kpSetIntegralAdjacentSelectedTensor D hA S μ hμ μloc hμloc i j hij s c f e Φ hΦ hf ν a x
      (fun k hk q => ⟨((hF k hk q).2 ν hν x).1, ((hF k hk q).2 ν hν x).2.1⟩)
  · change H ν = (Q z / Q (z + 1)) * J
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hQne).mpr
    change H ν * Q (z + 1) = Q z * J
    rw [mul_comm (H ν)]
    simp only [H, J, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [← mul_left_comm (c k), hprod k hk, mul_left_comm (c k)]

end Langlands.KazhdanPatterson
