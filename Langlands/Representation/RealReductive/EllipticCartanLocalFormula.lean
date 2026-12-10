import Langlands.Representation.RealReductive.EllipticCartanComponentAverage

/-! # Extending a constituent's elliptic Cartan formula -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "N" => Subgroup.normalizer (B : Set R.zeroGroup)
local notation "Q" => R.zeroGroup ⧸ Subgroup.connectedComponentOfOne R.zeroGroup
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => R.cartanIdentityComponentWeylSubgroup 𝔥
local notation "innerOfConnected" => connectedRealPointsInnerType A G R hconn
local notation "liftZ" => rhoCoverCentralLift innerOfConnected P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "weylMap" => rhoCoverWeylMap hconn (And.left hell) hP
local notation "ε" => cartanWeylSignature hconn (And.left hell) (P := P)

attribute [local instance] connectedComponentNormal

/-- The Weyl map on the part of the ρ-cover over the identity component. -/
def rhoCoverWeylMapOnIdentityComponent (w : W) : Btilde₀ →* Btilde₀ :=
  ((weylMap w).comp (Subgroup.subtype Btilde₀)).codRestrict Btilde₀ fun x =>
    rhoCoverWeylMap_mem_onIdentityComponent hell hconn hP w x.2

local notation "weylMap₀" => rhoCoverWeylMapOnIdentityComponent hconn hell hP

theorem coe_rhoCoverWeylMapOnIdentityComponent (w : W) (x : Btilde₀) :
    (weylMap₀ w x : Btilde) = weylMap w x.1 := rfl

private theorem weylDenominator_ne_zero_of_mem_regular {x : Btilde} (hx : x ∈ reg) :
    Δ x ≠ 0 := by
  have hr (α) (hα : α ∈ P) : (R.cartanRootCharacter 𝔥 α x.1.1 : ℂ) ≠ 1 := hx α hα
  refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun α hα => ?_)
  rw [sub_ne_zero, ne_comm, Units.val_inv_eq_inv_val]
  intro h
  exact hr α hα (by simpa only [inv_inv, inv_one] using congrArg (fun z : ℂ => z⁻¹) h)

private theorem localNumerator_centralLift_mul (ω : ZB →* ℂˣ) {Φ : R.zeroGroup → ℂ}
    (z : ZB) {x : Btilde}
    (hΦ : Φ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) = (ω z : ℂ) * Φ (proj x)) :
    Δ (liftZ z * x) * Φ (proj (liftZ z * x)) = (ω z : ℂ) * (Δ x * Φ (proj x)) := by
  rw [weylDenominator_centralLift_mul, map_mul, show proj (liftZ z) = z.1 from rfl,
    Subgroup.coe_mul, hΦ, mul_left_comm]

set_option maxHeartbeats 450000 in
/-- A local Weyl numerator and a component average give a full elliptic Cartan expansion
when the constituent and the original character transform by the same central factor. -/
theorem exists_weylAlternatingExpansion_of_component_formula
    (r : Q → N) (hr : ∀ q, R.cartanNormalizerComponentMap 𝔥 (r q) = q)
    {Φ Θ : R.zeroGroup → ℂ} {c d : ℂ} (ω : ZB →* ℂˣ) (η₀ : Btilde₀ →* ℂˣ)
    (hηc : Continuous η₀)
    (hηs : η₀ ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1)
    (hΦ : ∀ x : Btilde₀, x.1 ∈ reg →
      Δ x.1 * Φ (proj x.1) = d * ∑ᶠ j : J, ε j * (η₀ (weylMap₀ j x) : ℂ))
    (hΘ : ∀ x ∈ Btilde₀, x ∈ reg →
      Θ (proj x) = c * ∑ᶠ q : Q, Φ (proj (weylMap (r q : W) x)))
    (hΦz : ∀ (z : ZB), liftZ z ∈ Btilde₀ → ∀ x ∈ Btilde₀, x ∈ reg →
      Φ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) = (ω z : ℂ) * Φ (proj x))
    (hΘz : ∀ (z : ZB) (x : Btilde), x ∈ reg →
      Θ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) = (ω z : ℂ) * Θ (proj x)) :
    ∃ (η : Btilde →* ℂˣ) (C : ℂ),
      R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η C := by
  classical
  by_cases hnonzero : ∃ x : Btilde₀, x.1 ∈ reg ∧ Δ x.1 * Φ (proj x.1) ≠ 0
  · obtain ⟨x, hx, hnx⟩ := hnonzero
    have hagree (z : ZB) (hz : liftZ z ∈ Btilde₀) : η₀ ⟨liftZ z, hz⟩ = ω z := by
      let z₀ : Btilde₀ := ⟨liftZ z, hz⟩
      have hxz : (z₀ * x).1 ∈ reg := (centralLift_mul_mem_rhoCoverRegularSet _ z x.1).mpr hx
      have ha (j : J) : weylMap₀ j z₀ = z₀ :=
        Subtype.ext (rhoCoverWeylMap_centralLift hconn hell.1 hP j z)
      let : Finite W := R.finite_cartanWeylGroup_of_thetaStable innerOfConnected hell.1
      let : Fintype J := Fintype.ofFinite J
      have hy : Δ (z₀ * x).1 * Φ (proj (z₀ * x).1) =
          (η₀ z₀ : ℂ) * (Δ x.1 * Φ (proj x.1)) := by
        rw [hΦ (z₀ * x) hxz, hΦ x hx]
        simp only [map_mul, ha, Units.val_mul, finsum_eq_sum_of_fintype]
        rw [mul_left_comm (η₀ z₀ : ℂ) d]
        apply congrArg (d * ·)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ =>
          mul_left_comm (ε j) (η₀ z₀ : ℂ) (η₀ (weylMap₀ j x) : ℂ)
      exact Units.ext (mul_right_cancel₀ hnx
        (hy.symm.trans (localNumerator_centralLift_mul hconn ω z (hΦz z hz x.1 x.2 hx))))
    obtain ⟨η, hη, hηz, hη₀⟩ :=
      exists_rhoCoverCharacter_of_centralProduct hconn innerOfConnected hell ω η₀ hηc hagree
    have he (x : Btilde₀) : η x.1 = η₀ x := DFunLike.congr_fun hη₀ x
    have hz (z : ZB) : η (liftZ z) = ω z := DFunLike.congr_fun hηz z
    have hΦ' (y : Btilde) (hy : y ∈ Btilde₀) (hry : y ∈ reg) :
        Δ y * Φ (proj y) = d * ∑ᶠ j : J, ε j * (η (weylMap j y) : ℂ) := by
      simpa only [← he, coe_rhoCoverWeylMapOnIdentityComponent] using hΦ ⟨y, hy⟩ hry
    let C := c * d * (Nat.card (cartanComponentToWeylQuotient hell innerOfConnected).ker : ℂ)
    refine ⟨η, C, (isGenuineRhoCoverCharacter_iff_apply_sign η).mpr ⟨hη, ?_⟩, ?_⟩
    · exact (he ⟨_, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩).trans hηs
    · exact isWeylAlternatingExpansion_of_onIdentityComponent hconn hell.1 hP hell
        (fun z y hy => by rw [hz]; exact hΘz z y hy)
        (weylAlternant_of_component_sum hell hconn hP r hr hΦ' hΘ)
  · have hvanish (y : Btilde) (hy : y ∈ Btilde₀) (hry : y ∈ reg) : Φ (proj y) = 0 := by
      have hzero : Δ y * Φ (proj y) = 0 := by
        by_contra hne
        exact hnonzero ⟨⟨y, hy⟩, hry, hne⟩
      exact (mul_eq_zero.mp hzero).resolve_left (weylDenominator_ne_zero_of_mem_regular hry)
    have hlocal (y : Btilde) (hy : y ∈ Btilde₀) (hry : y ∈ reg) : Θ (proj y) = 0 := by
      rw [hΘ y hy hry]
      simp only [fun q => hvanish (weylMap (r q : W) y)
        (rhoCoverWeylMap_mem_onIdentityComponent hell hconn hP _ hy)
        (rhoCoverWeylMap_mem_regular hconn hell.1 hP _ hry), finsum_zero, mul_zero]
    have hzero (y : Btilde) (hy : y ∈ reg) : Θ (proj y) = 0 := by
      obtain ⟨⟨z, x⟩, rfl⟩ := rhoCoverCentralMultiplication_surjective hconn innerOfConnected hell y
      rw [rhoCoverCentralMultiplication_apply] at hy ⊢
      have hx := (centralLift_mul_mem_rhoCoverRegularSet innerOfConnected z x.1).mp hy
      rw [map_mul, show proj (liftZ z) = z.1 from rfl, Subgroup.coe_mul, hΘz z x.1 hx,
        hlocal x.1 x.2 hx, mul_zero]
    let η := (MonoidHom.snd B ℂˣ).comp (Subgroup.subtype (R.rhoCover 𝔥 P))
    refine ⟨η, 0, (isGenuineRhoCoverCharacter_iff_apply_sign η).mpr ⟨?_, rfl⟩, ?_⟩
    · exact continuous_snd.comp continuous_subtype_val
    · apply isWeylAlternatingExpansion_of_onIdentityComponent hconn hell.1 hP hell
      · intro z y hy
        have hzy := (centralLift_mul_mem_rhoCoverRegularSet innerOfConnected z y).mpr hy
        rw [hzero y hy, mul_zero]
        simpa only [map_mul, show proj (liftZ z) = z.1 from rfl, Subgroup.coe_mul] using hzero _ hzy
      · intro y _ hy
        rw [hzero y hy, mul_zero, zero_mul]

end Langlands.RealReductive.RealReductiveGroup
