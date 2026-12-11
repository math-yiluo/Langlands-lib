import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentCharacter
import Langlands.Representation.RealReductive.EllipticCartanLocalFormula
import Langlands.Representation.RealReductive.FiniteCentralProductSquareIntegrableProof
import Langlands.Representation.RealReductive.RegularCharacterTranslation

/-! # Weyl expansion from an identity-component constituent -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => R.cartanIdentityComponentWeylSubgroup 𝔥
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P

attribute [local instance] connectedComponentNormal

/-- The projection of a point in the restricted ρ-cover to the identity component of `⁰G`. -/
def rhoCoverProjectionToIdentityComponent (x : Btilde₀) : H :=
  ⟨(proj x.1 : R.zeroGroup), x.2⟩

set_option maxHeartbeats 600000 in
/-- The local alternant of an identity-component constituent transfers to the whole elliptic
Cartan when the central Cartan elements act by a common scalar and the constituent's
conjugate character sum is a nonzero multiple of the ambient character. -/
theorem exists_weylAlternatingExpansion_of_identityComponent_character_sum
    (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (θ : (R.zeroReductive hI).identityComponent.zeroGroup → ℂ)
    (hθ : let S := (R.zeroReductive hI).identityComponent
      IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
        (1 : S.splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
          S.zeroGroup.subtype) θ)
    (ω : ZB →* ℂˣ)
    (hω : ∀ (z : ZB) y, (δ.restrict R.zeroGroup).action ((z : R.cartanSubgroup 𝔥) :
      R.zeroGroup) y = (ω z : ℂ) • y)
    (c : ℂ) (hc₀ : c ≠ 0)
    (hsum : ∀ (r : R.zeroGroup ⧸ H → R.zeroGroup), (∀ q, QuotientGroup.mk (r q) = q) →
      ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
        normalSubgroupCharacterSum H r (θ ∘ R.zeroGroupIdentityComponentPoint hI) x =
          c * Θ (x : R.zeroGroup))
    (η₀ : Btilde₀ →* ℂˣ) (hηc : Continuous η₀)
    (hηs : η₀ ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1)
    (d : ℂ) (hlocal : ∀ x : Btilde₀, x.1 ∈ reg →
      Δ x.1 * θ (R.zeroGroupIdentityComponentPoint hI (rhoCoverProjectionToIdentityComponent x)) =
        d * ∑ᶠ j : J, cartanWeylSignature hconn hell.1 (P := P) j *
          (η₀ (rhoCoverWeylMapOnIdentityComponent hconn hell hP j x) : ℂ)) :
    ∃ (η : Btilde →* ℂˣ) (D : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η D := by
  classical
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let σ := (δ.restrict R.zeroGroup).subrepresentation H C hC hstab
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S.zeroGroup.subtype
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  let : ν.IsHaarMeasure := by
    have hopen : IsOpen (S.zeroGroup : Set H) := by
      rw [R.zeroGroup_identityComponent_zeroReductive hI, Subgroup.coe_top]
      exact isOpen_univ
    let := R.secondCountableTopology_zeroGroup
    exact Measure.IsHaarMeasure.comap (f := S.zeroGroup.subtype) (mH := inferInstance) μH
      hopen.isOpenEmbedding_subtypeVal
  have hS : S.IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  let Φ := extendIdentityComponentByZero (θ ∘ R.zeroGroupIdentityComponentPoint hI)
  have hΦ (g : H) : Φ (g : R.zeroGroup) = θ (R.zeroGroupIdentityComponentPoint hI g) :=
    extendIdentityComponentByZero_coe _ g
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  choose r hr using R.surjective_cartanNormalizerComponentMap hI hell
  have hreg {x : Btilde} (hx : x ∈ reg) : R.IsRegular ((proj x : R.zeroGroup) : G) :=
    R.isRegular_of_mem_rhoCoverRegularSet hconn hell.1 hP
      (fun _ => R.finrank_cartanRootSpace_eq_one hell.1) hx
  refine exists_weylAlternatingExpansion_of_component_formula hconn hell hP r hr
    (Φ := Φ) (c := c⁻¹) (d := d) ω η₀ hηc hηs (fun x hx => ?_) (fun x hx hrx => ?_) ?_ ?_
  · rw [← show (rhoCoverProjectionToIdentityComponent x : R.zeroGroup) = proj x.1 from rfl, hΦ]
    exact hlocal x hx
  · let r₀ (q : R.zeroGroup ⧸ H) : R.zeroGroup := r q
    have hr₀ (q : R.zeroGroup ⧸ H) : QuotientGroup.mk (r₀ q) = q := hr q
    let x₀ : H := rhoCoverProjectionToIdentityComponent ⟨x, hx⟩
    have he (q : R.zeroGroup ⧸ H) :
        (proj (rhoCoverWeylMap hconn hell.1 hP (r q : W) x) : R.zeroGroup) =
          ((normalSubgroupConjugation H (r₀ q)).symm x₀ : R.zeroGroup) := by
      rw [normalSubgroupConjugation_symm_coe, rhoCoverWeylMap_mk]
      change (((rhoCoverWeylHom (connectedRealPointsInnerType A G R hconn) hell.1 hP
        (r q) x).1.1 : R.zeroGroup)) = _
      rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
      rfl
    have hsum' := hsum r₀ hr₀ x₀ (hreg hrx)
    simp only [normalSubgroupCharacterSum, Function.comp_apply] at hsum'
    simp only [he, hΦ, hsum', inv_mul_cancel_left₀ hc₀]
    rfl
  · intro z hz x hx hrx
    let zH : H := ⟨iZ z, hz⟩
    let xH : H := rhoCoverProjectionToIdentityComponent ⟨x, hx⟩
    let zS := R.zeroGroupIdentityComponentPoint hI zH
    let xS := R.zeroGroupIdentityComponentPoint hI xH
    have hzS : (zS : H) ∈ Subgroup.center H := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp z.2 (g : R.zeroGroup)
    have hzσ (y : σ.Space) : σ.action (zS : H) y = (ω z : ℂ) • y := by
      apply Subtype.ext
      exact hω z y.1
    have hxS : S.IsRegular (xS : H) :=
      (R₀.isRegular_identityComponent_iff _).mpr ((R.isRegular_zeroReductive_iff hI _).mpr (hreg hrx))
    have hχS : Continuous (1 : S.splitComponent →* ℂˣ) := by
      change Continuous (fun _ : S.splitComponent => (1 : ℂˣ))
      exact continuous_const
    have he := S.regularCharacterFunction_mul_of_mem_center (μ := ν) hS hχS hθ zS hzS
      (ω z : ℂ) hzσ xS hxS
    change Φ ((zH * xH : H) : R.zeroGroup) = (ω z : ℂ) * Φ (xH : R.zeroGroup)
    rw [hΦ, hΦ]
    exact he
  · intro z x hx
    exact R.regularCharacterFunction_mul_of_mem_center hI hχ hΘ (iZ z)
      (R.mem_center_of_mem_center_zeroGroup hI z.2) (ω z : ℂ) (hω z) (proj x) (hreg hx)

/-- For an irreducible unitary restriction to `⁰G`, the Weyl formula of one identity-component
constituent yields a Weyl formula for the ambient character on the entire elliptic Cartan. -/
theorem exists_weylAlternatingExpansion_of_identityComponent_constituent
    (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (hunit : (δ.restrict R.zeroGroup).IsUnitary) (hirr : (δ.restrict R.zeroGroup).IsIrreducible)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space)) (hne : C ≠ ⊥)
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (θ : (R.zeroReductive hI).identityComponent.zeroGroup → ℂ)
    (hθ : let S := (R.zeroReductive hI).identityComponent
      IsRegularCharacterFunction ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
        (1 : S.splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
          S.zeroGroup.subtype) θ)
    (η₀ : Btilde₀ →* ℂˣ) (hηc : Continuous η₀)
    (hηs : η₀ ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1)
    (d : ℂ) (hlocal : ∀ x : Btilde₀, x.1 ∈ reg →
      Δ x.1 * θ (R.zeroGroupIdentityComponentPoint hI (rhoCoverProjectionToIdentityComponent x)) =
        d * ∑ᶠ j : J, cartanWeylSignature hconn hell.1 (P := P) j *
          (η₀ (rhoCoverWeylMapOnIdentityComponent hconn hell hP j x) : ℂ)) :
    ∃ (η : Btilde →* ℂˣ) (D : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η D := by
  let iZ : ZB →* R.zeroGroup := (R.cartanSubgroup 𝔥).subtype.comp (ZB).subtype
  obtain ⟨ω₁, hω⟩ := (δ.restrict R.zeroGroup).exists_circle_character hirr hunit iZ
    (fun z g => (Subgroup.mem_center_iff.mp z.2 g).symm)
  obtain ⟨c, hc, hsum⟩ := R.exists_identityComponent_character_sum
    hconn hI hχ hΘ hunit hirr C hC hne hstab θ hθ
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa only [Complex.zero_re] using hc)
  exact exists_weylAlternatingExpansion_of_identityComponent_character_sum hconn hell hP hI
    hχ hΘ C hC hstab θ hθ (Circle.toUnits.comp ω₁) hω c hc₀ hsum η₀ hηc hηs d hlocal

end Langlands.RealReductive.RealReductiveGroup
