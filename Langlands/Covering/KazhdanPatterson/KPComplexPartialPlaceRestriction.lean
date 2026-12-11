import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialLocalCovariance
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.GenuineBorelRightTranslation

/-! # The complex principal series after complementary archimedean integration -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open NumberField Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.KazhdanPatterson.SimpleFiber
open scoped Classical ContDiff Manifold Matrix.Norms.Operator RestrictedProduct

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (ξ : kpPowerCenterPreimage D c →* ℂˣ)

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "vC" => (Sum.inr ⟨v₀, hv⟩ : I)
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "M" => kpPowerCenterPreimage D c
local notation "H" => Fin r → ℂ
local notation "G" => GeneralLinear r ℂ

set_option quotPrecheck true

/-- The polar diagonal parameters of an adelic inducing character also describe the
smooth restriction of a flat section integrated at other archimedean places. -/
def KPComplexPartialPlaceRestrictionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  ∀ (hA : ∀ a : A, a ^ n = 1), Continuous ξ →
  ∀ (s : G →* E) (hs : ∀ x, p (s x) = (P vC).inclusion r x), Continuous s →
    ∃ (k : Fin r → ℤ) (e : H),
      (∀ a : Fin r → ℂˣ, (ξ (kpComplexPlaceDiagonalLift D c hv s hs a) : ℂ) =
        ∏ i, kpComplexCharacter (k i) (e i) (a i)) ∧
      ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
        (∀ ν : H, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν ξ) (flatBorelFamily p f ν)) →
        ∀ (ν : H) (S : Finset I), vC ∉ S → ∀ (w : I → W) (b : ∀ j : I, V j) (g : E),
        let F := kpPartialArchimedeanInversionIntegral D hA S w b (flatBorelFamily p f ν)
        IsArchimedeanSmooth p F →
        (fun x => F (s x * g)) ∈ principalSeries ℂ r (kpComplexCharacterFamily k (ν + e))

theorem kpComplexPartialPlaceRestriction : KPComplexPartialPlaceRestrictionStatement D c hv U ξ := by
  intro hA hξ s hs hsc
  let P₀ : ArchimedeanPlaceModel K ℂ := .ofIsComplex hv
  have hs₀ (x : G) : p (s x) = P₀.inclusion r x := hs x
  obtain ⟨k, e, hdiag, hflat⟩ := kpComplexPlaceFlatRestriction D c hv U ξ hA hξ s hs hsc
  refine ⟨k, e, hdiag, ?_⟩
  intro f hf hind ν S hS w b g F hF
  let fν := flatBorelFamily p f ν
  have hunit : P₀.component (p (1 : E)) = 1 := by rw [map_one, map_one]
  have hSmooth := contMDiff_comp_complexPlaceLift P₀ (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA) s hs₀ hsc (hF.rightTranslation g) 1 hunit
  change ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ (fun x => F ((s x * 1) * g)) at hSmooth
  refine ⟨by simpa only [mul_one] using hSmooth, ?_⟩
  intro a u x
  let d := Iwasawa.diagonalUnits a * u.val
  let z := principalSeriesCharacter ℂ r (kpComplexCharacterFamily k (ν + e)) a
  let dLift : V vC := ⟨s d, ⟨d, (hs d).symm⟩⟩
  have hlocal (y : E) : fν ((dLift : E) * y) = z * fν y := by
    let yv : G := P₀.component (p y)
    let y₀ := (s yv)⁻¹ * y
    have hy₀ : P₀.component (p y₀) = 1 := by
      simp only [y₀, map_mul, map_inv, hs₀, ArchimedeanPlaceModel.component_inclusion, yv, inv_mul_cancel]
    have hy : s yv * y₀ = y := by simp [y₀]
    have hdy : s (d * yv) * y₀ = s d * y := by rw [map_mul, mul_assoc, hy]
    have hval := ((hflat f hf hind y₀ hy₀).1 (ν + e)).2 a u yv
    change kpComplexPlaceFlatFamily D s y₀ e f (ν + e) (d * yv) =
      z * kpComplexPlaceFlatFamily D s y₀ e f (ν + e) yv at hval
    simp only [kpComplexPlaceFlatFamily, add_sub_cancel_right, hdy, hy] at hval
    have hB : borelIwasawaHeightCharacter ν (p y₀) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ (inv_ne_zero hB)
    change (borelIwasawaHeightCharacter ν (p y₀))⁻¹ * fν (s d * y) = _
    exact hval.trans (mul_left_comm _ _ _)
  change F (s (d * x) * g) = z * F (s x * g)
  rw [map_mul, mul_assoc]
  exact kpPartialArchimedeanInversionIntegral_of_localCovariance D hA S hS w b fν dLift z hlocal (s x * g)

end Langlands.KazhdanPatterson
