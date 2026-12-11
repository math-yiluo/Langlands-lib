import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.CartanOccurrenceCoefficient
import Langlands.Representation.RealReductive.EllipticCartanCompactRootStabilizer
import Langlands.Representation.RealReductive.EllipticCartanComponentAverage

/-! # The prescribed character in a component-averaged elliptic numerator -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

attribute [local instance] connectedComponentNormal

local notation "B" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (B : Set R.zeroGroup)
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Q" => R.zeroGroup ⧸ H
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "den" => R.weylDenominator 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥

/-- Choose representatives of the component group in the elliptic Cartan normalizer. -/
def cartanNormalizerComponentRepresentative (hI : R.IsInnerType) (hell : R.IsEllipticCartan 𝔥)
    (q : Q) : N :=
  (R.surjective_cartanNormalizerComponentMap hI hell q).choose

theorem cartanNormalizerComponentMap_representative
    (hI : R.IsInnerType) (hell : R.IsEllipticCartan 𝔥) (q : Q) :
    R.cartanNormalizerComponentMap 𝔥 (cartanNormalizerComponentRepresentative hI hell q) = q :=
  (R.surjective_cartanNormalizerComponentMap hI hell q).choose_spec

variable (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "weylMap" => rhoCoverWeylMap hc (And.left hell) hP
local notation "ε" => cartanWeylSignature hc (And.left hell) (P := P)

private theorem componentWeylKernel_card_ne_zero :
    (Nat.card (cartanComponentToWeylQuotient hell hI).ker : ℂ) ≠ 0 := by
  let : Finite Q := (compactCartanIdentityComponent (R.zeroReductive hI)).2.2.1
  exact_mod_cast (Nat.card_pos (α := (cartanComponentToWeylQuotient hell hI).ker)).ne'

/-- A nonzero scalar multiple of the identity-component numerator yields a
nonzero coefficient of its seed after component averaging and central translation. -/
theorem exists_rhoCoverCoefficient_of_component_character_average
    {Φ Θ : R.zeroGroup → ℂ} {η : Btilde →* ℂˣ} (hη : Continuous η)
    (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η)
    (r : Q → N) (hr : ∀ q, R.cartanNormalizerComponentMap 𝔥 (r q) = q)
    {c d : ℂ} (hcd : c * d ≠ 0)
    (hΦ : ∀ x ∈ Btilde₀, x ∈ reg →
      den x * Φ (proj x) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ))
    (hΘ : ∀ x ∈ Btilde₀, x ∈ reg →
      Θ (proj x) = c * ∑ᶠ q : Q, Φ (proj (weylMap (r q : W) x)))
    (hΘz : ∀ (z : ZB) (x : Btilde), x ∈ reg →
      Θ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) =
        (η (rhoCoverCentralLift hI P z) : ℂ) * Θ (proj x)) :
    ∃ a : ℂ, a ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η a := by
  let : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hell.1
  have hlocal := weylAlternant_of_component_sum hell hc hP r hr hΦ hΘ
  have hexp := isWeylAlternatingExpansion_of_onIdentityComponent hc hell.1 hP hell hΘz hlocal
  exact R.exists_rhoCoverCoefficient_of_weylAlternatingExpansion 𝔥 hI hell hP hη hexp
    (mul_ne_zero hcd (componentWeylKernel_card_ne_zero hc hell)) hN

/-- If a seed has no negative-signature stabilizer, its identity-component
alternant is nonzero at some regular point. -/
theorem exists_identityComponentCartanAlternant_ne_zero
    {η : Btilde →* ℂˣ} (hη : Continuous η)
    (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η) :
    ∃ x ∈ Btilde₀, x ∈ reg ∧ (∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ)) ≠ 0 := by
  by_contra hn
  have hΦ (x : Btilde) (hx : x ∈ Btilde₀) (hxreg : x ∈ reg) :
      den x * (0 : ℂ) = 1 * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ) := by
    have hz : (∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ)) = 0 := by
      by_contra hne
      exact hn ⟨x, hx, hxreg, hne⟩
    rw [hz, mul_zero, mul_zero]
  obtain ⟨a, ha, hcoef⟩ := exists_rhoCoverCoefficient_of_component_character_average hc hell hP hη hN
    (cartanNormalizerComponentRepresentative hI hell)
    (cartanNormalizerComponentMap_representative hI hell)
    (Φ := fun _ => 0) (Θ := fun _ => 0) (c := 1) (d := 1)
    (by simp) hΦ (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  let ηc : Btilde →ₜ* ℂˣ := ⟨η, hη⟩
  have hzero : R.IsRhoCoverCoefficient 𝔥 P (fun _ => 0) ηc.toMonoidHom 0 :=
    isRhoCoverCoefficient_iff_exists_characterSum.mpr ⟨0, by simp, fun _ _ => by simp⟩
  exact ha (eq_of_isRhoCoverCoefficient hc hell.1 hP hcoef hzero)

end Langlands.RealReductive.RealReductiveGroup
