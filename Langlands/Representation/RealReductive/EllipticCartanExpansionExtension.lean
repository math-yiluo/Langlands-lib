import Langlands.Representation.RealReductive.EllipticCartanWeylAverage
import Langlands.Representation.RealReductive.EllipticRhoCoverCentralProduct

/-! # Extending elliptic Weyl expansions from the identity component -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hconn : R.IsConnectedRealPoints)
  (hh : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "N" => Subgroup.normalizer (B : Set R.zeroGroup)
local notation "W" => R.cartanWeylGroup 𝔥
local notation "innerOfConnected" => (connectedRealPointsInnerType A G R hconn)
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "weylMap" => rhoCoverWeylMap hconn hh hP
local notation "ε" => cartanWeylSignature hconn hh (P := P)

variable {hconn hh hP} in
private theorem cartanRootCharacter_centralLift_mul (hI : R.IsInnerType) (z : ZB) (x : Btilde)
    (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanRootCharacter 𝔥 α (rhoCoverCentralLift hI P z * x).1.1 =
      R.cartanRootCharacter 𝔥 α x.1.1 := by
  change R.cartanRootCharacter 𝔥 α (z.1 * x.1.1) = R.cartanRootCharacter 𝔥 α x.1.1
  rw [map_mul, cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup hI, one_mul]

/-- The Weyl denominator is unchanged by multiplication by a central lift. -/
theorem weylDenominator_centralLift_mul (hI : R.IsInnerType) (z : ZB) (x : Btilde) :
    Δ (rhoCoverCentralLift hI P z * x) = Δ x := by
  have hsecond : (rhoCoverCentralLift hI P z * x).1.2 = x.1.2 := one_mul _
  unfold weylDenominator
  simp only [hsecond, cartanRootCharacter_centralLift_mul]

theorem centralLift_mul_mem_rhoCoverRegularSet (hI : R.IsInnerType) (z : ZB) (x : Btilde) :
    rhoCoverCentralLift hI P z * x ∈ reg ↔ x ∈ reg := by
  simp only [rhoCoverRegularSet, Set.mem_ofPred_eq, cartanRootCharacter_centralLift_mul]

/-- Weyl transport fixes the canonical lift of a central Cartan element. -/
theorem rhoCoverWeylMap_centralLift (w : W) (z : ZB) :
    weylMap w (rhoCoverCentralLift innerOfConnected P z) = rhoCoverCentralLift innerOfConnected P z := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  apply Subtype.ext
  rw [rhoCoverWeylMap_mk, coe_rhoCoverWeylHom, weylConjHom_apply, coe_rhoCoverCentralLift]
  apply Prod.ext
  · apply Subtype.ext
    rw [coe_cartanConj]
    change (n : R.zeroGroup)⁻¹ * (z.1 : R.zeroGroup) * n = (z.1 : R.zeroGroup)
    have hcomm : (n : R.zeroGroup)⁻¹ * (z.1 : R.zeroGroup) =
        (z.1 : R.zeroGroup) * (n : R.zeroGroup)⁻¹ :=
      Subgroup.mem_center_iff.mp z.2 (n : R.zeroGroup)⁻¹
    rw [hcomm, mul_assoc, inv_mul_cancel, mul_one]
  · rw [one_mul, rhoShiftCharacter_apply]
    exact Finset.prod_eq_one fun α _ => cartanRootCharacter_eq_one_of_mem_cartanCentralSubgroup innerOfConnected α z

/-- The alternating sum of the Weyl translates of a character on the ρ-cover. -/
def rhoCoverWeylAlternant (η : Btilde →* ℂˣ) (x : Btilde) : ℂ :=
  ∑ᶠ w : W, ε w * (η (weylMap w x) : ℂ)

theorem rhoCoverWeylAlternant_centralLift_mul (η : Btilde →* ℂˣ) (z : ZB) (x : Btilde) :
    rhoCoverWeylAlternant hconn hh hP η (rhoCoverCentralLift innerOfConnected P z * x) =
      (η (rhoCoverCentralLift innerOfConnected P z) : ℂ) * rhoCoverWeylAlternant hconn hh hP η x := by
  let : Finite W := R.finite_cartanWeylGroup_of_thetaStable innerOfConnected hh
  let : Fintype W := Fintype.ofFinite W
  simp only [rhoCoverWeylAlternant, finsum_eq_sum_of_fintype, map_mul,
    rhoCoverWeylMap_centralLift hconn hh hP, Units.val_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- An alternating formula on the regular part above the identity component extends to every
regular Cartan point when the character representative and numerator have the same central factor. -/
theorem isWeylAlternatingExpansion_of_onIdentityComponent (hell : R.IsEllipticCartan 𝔥)
    {Θ : R.zeroGroup → ℂ} {η : Btilde →* ℂˣ} {c : ℂ}
    (hΘ : ∀ (z : ZB) (x : Btilde), x ∈ reg →
      Θ ((z.1 : R.zeroGroup) * (proj x : R.zeroGroup)) =
        (η (rhoCoverCentralLift innerOfConnected P z) : ℂ) * Θ (proj x))
    (hlocal : ∀ x ∈ R.rhoCoverOnIdentityComponent 𝔥 P, x ∈ reg →
      Δ x * Θ (proj x) = c * rhoCoverWeylAlternant hconn hh hP η x) :
    R.IsWeylAlternatingExpansion 𝔥 P Θ η c := by
  refine ⟨fun w x => (η (weylMap w x) : ℂ), ε, ?_, ?_⟩
  · intro n P' hP'
    have he := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport innerOfConnected hh n P P').1 hP'
    refine ⟨(cartanWeylSignature_mk hconn hh n).trans (congrArg (R.imaginarySignature 𝔥 P) he.symm),
      funext fun x => ?_⟩
    change (η (weylMap (n : W) x) : ℂ) = _
    rw [rhoCoverWeylMap_mk, rhoCoverWeylTranslate_eq innerOfConnected hh hP n hP']
  · intro x hx
    obtain ⟨⟨z, y⟩, rfl⟩ := rhoCoverCentralMultiplication_surjective hconn innerOfConnected hell x
    rw [rhoCoverCentralMultiplication_apply] at hx ⊢
    have hy := (centralLift_mul_mem_rhoCoverRegularSet innerOfConnected z y.1).mp hx
    change Δ (rhoCoverCentralLift innerOfConnected P z * y.1) *
      Θ (proj (rhoCoverCentralLift innerOfConnected P z * y.1)) =
        c * rhoCoverWeylAlternant hconn hh hP η (rhoCoverCentralLift innerOfConnected P z * y.1)
    rw [weylDenominator_centralLift_mul, rhoCoverWeylAlternant_centralLift_mul,
      map_mul, show proj (rhoCoverCentralLift innerOfConnected P z) = z.1 from rfl, Subgroup.coe_mul,
      hΘ z y.1 hy, mul_left_comm (Δ y.1), hlocal y.1 y.2 hy, mul_left_comm]

end Langlands.RealReductive.RealReductiveGroup
