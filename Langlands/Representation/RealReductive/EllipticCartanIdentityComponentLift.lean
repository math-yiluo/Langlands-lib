import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentFormulaData

/-! # Lifting compact Cartan characters to the ρ-cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (hI : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)

local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱₀" => R.zeroCartanSubalgebra hI 𝔥
local notation "𝔱" => identityComponentCartan R₀ 𝔱₀
local notation "T" => compactCartanSubgroup S 𝔱
local notation "N₁" => weylNormalizer (Subgroup.connectedComponentOfOne H) T
local notation "iN" => R.cartanIdentityComponentNormalizerInclusion hI hconn hell
local notation "φ" => R.cartanIdentityComponentWeylEquiv hI hconn hell
local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "π" => rhoCoverCompactCartanProjection (P := P) hI (And.left (And.left hell))
local notation "i" => R.cartanIdentityComponentLieInclusion hI 𝔥
local notation "res" => R.cartanIdentityComponentRootRestriction hI 𝔥
local notation "wh" => rhoCoverWeylMapOnIdentityComponent hconn hell hP
local notation "s" =>
  (Subtype.mk (rhoCoverSign R 𝔥 P) rhoCoverSign_mem_rhoCoverOnIdentityComponent : Btilde₀)

/-- Lift a compact Cartan character by the second coordinate of the ρ-cover and the
shift from the chosen positive system to the positive system of its formula. -/
def liftIdentityComponentCartanCharacter (Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (ξ : T →* ℂˣ) : Btilde₀ →* ℂˣ :=
  (((MonoidHom.snd B ℂˣ).comp (Btilde).subtype) * ((R.rhoShiftCharacter 𝔥 P Q).comp proj)).comp
    (Btilde₀).subtype * (ξ.comp π)

local notation "κ" => liftIdentityComponentCartanCharacter (P := P) hI hell Q

theorem liftIdentityComponentCartanCharacter_apply (ξ : T →* ℂˣ) (x : Btilde₀) :
    κ ξ x = (x.1.1.2 * R.rhoShiftCharacter 𝔥 P Q (proj x.1)) * ξ (π x) := rfl

theorem continuous_liftIdentityComponentCartanCharacter (ξ : T →* ℂˣ) (hξ : Continuous ξ) :
    Continuous (κ ξ) := by
  exact ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).mul
    ((R.continuous_rhoShiftCharacter P Q).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))).mul
    (hξ.comp (continuous_rhoCoverCompactCartanProjection hI hell.1.1))

@[simp]
theorem liftIdentityComponentCartanCharacter_sign (ξ : T →* ℂˣ) : κ ξ s = -1 := by
  rw [liftIdentityComponentCartanCharacter_apply]
  change -1 * R.rhoShiftCharacter 𝔥 P Q 1 * ξ (π s) = -1
  have h : π s = 1 := Subtype.ext (Subtype.ext rfl)
  rw [h, map_one, map_one, mul_one, mul_one]

include hconn hP hQ in
private theorem rhoShiftCharacter_of_identityComponent_exp (x : Btilde₀) (X : 𝔱)
    (hX : (π x : H) = (S).exp (X : (S).lieAlgebra)) :
    (R.rhoShiftCharacter 𝔥 P Q (proj x.1) : ℂ) =
      Complex.exp ((R.rhoFunctional 𝔥 Q - R.rhoFunctional 𝔥 P) (i X)) := by
  have hmem : (i X : R.lieAlgebra) ∈ R.lieZeroGroup :=
    R.zeroLieInclusion_mem_lieZeroGroup hI ((R₀).identityComponentLieAlgEquiv X)
  obtain ⟨Y, hY⟩ := exists_cartanZeroToCartan_eq hmem
  have hb : proj x.1 = R.cartanZeroExpToSubgroup hconn hell.1.1 Y := by
    apply Subtype.ext
    have he := congrArg (fun b : H => (b : D)) hX
    rw [coe_rhoCoverCompactCartanProjection, identityComponent_exp_coe] at he
    apply Subtype.ext
    change ((proj x.1 : D) : G) = ((R.cartanZeroExp 𝔥 Y : D) : G)
    rw [coe_cartanZeroExp, hY]
    exact (congrArg (fun g : D => (g : G)) he).trans (R.coe_exp_zeroReductive hI _)
  rw [hb, rhoShiftCharacter_cartanZeroExp hconn hell.1 hP hQ, hY]

include hconn hP hQ in
/-- On an exponential the lifted character has parameter `ν` with the original ρ-shift. -/
theorem liftIdentityComponentCartanCharacter_of_exp {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : Δ = res '' (Q : Set (𝔥 →ₗ[ℝ] ℂ)))
    {ξ : T →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ} (hξ : (S).IsCharacterDifferential 𝔱 ξ (ν - rho Δ))
    (x : Btilde₀) (X : 𝔱) (hX : (π x : H) = (S).exp (X : (S).lieAlgebra)) :
    (κ ξ x : ℂ) = (x.1.1.2 : ℂ) * Complex.exp (ν X - R.rhoFunctional 𝔥 P (i X)) := by
  rw [liftIdentityComponentCartanCharacter_apply, Units.val_mul, Units.val_mul, mul_assoc,
    hξ X (π x) hX, rhoShiftCharacter_of_identityComponent_exp hI hconn hell hP hQ x X hX,
    ← Complex.exp_add, LinearMap.sub_apply, LinearMap.sub_apply,
    rho_identityComponent_eq hI hell.1.1 hQ hΔ]
  ring_nf

open Classical in
private theorem rhoFunctional_image_normalizerTransport_at_compactCartan (n : N₁) (X : 𝔱) :
    R.rhoFunctional 𝔥 (P.image (R.normalizerTransport hI hell.1 (iN n))) (i X) =
      R.rhoFunctional 𝔥 P (i ⟨(S).adjoint (n : H)⁻¹ X,
        R.adjoint_inv_mem_identityComponentCartan hI hconn hell n X.2⟩) := by
  classical
  rw [rhoFunctional, rhoFunctional, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_image (normalizerTransport_injective hI hell.1 (iN n)).injOn]
  congr 1

include hconn hell hP hQ in
set_option maxHeartbeats 600000 in
/-- Above the Cartan subgroup's identity component, the lifted characters with Weyl-related
differentials are translates by the action on the ρ-cover. -/
theorem liftIdentityComponentCartanCharacter_eq_weylMap_of_connectedComponent
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = res '' (Q : Set (𝔥 →ₗ[ℝ] ℂ)))
    {ξ ξ' : T →* ℂˣ} {lam : 𝔱 →ₗ[ℝ] ℂ} (n : N₁)
    (hξ : (S).IsCharacterDifferential 𝔱 ξ (lam - rho Δ))
    (hξ' : (S).IsCharacterDifferential 𝔱 ξ'
      ((S).weylAct 𝔱 (n : H)
        (fun _ hX => R.adjoint_inv_mem_identityComponentCartan hI hconn hell n hX) lam - rho Δ))
    (x : Btilde₀) (hx : proj x.1 ∈ connectedComponent (1 : B)) :
    κ ξ' x = κ ξ (wh (φ (QuotientGroup.mk n)) x) := by
  classical
  obtain ⟨Y, hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hconn hell.1.1 hx
  obtain ⟨X, _, hX⟩ := exists_identityComponentCartan_exp hI hell.1.1 Y
  have hxexp : (π x : H) = (S).exp (X : (S).lieAlgebra) := by
    apply Subtype.ext
    rw [coe_rhoCoverCompactCartanProjection, hX]
    exact hY.symm
  let j := φ (QuotientGroup.mk n)
  let y := wh j x
  let P' := P.image (R.normalizerTransport hI hell.1 (iN n))
  have hp : (y.1 : B × ℂˣ) =
      (R.cartanConj 𝔥 (iN n) (proj x.1), x.1.1.2 * R.rhoShiftCharacter 𝔥 P P' (proj x.1)) := by
    change ((rhoCoverWeylMap hconn hell.1 hP j x.1 : Btilde) : B × ℂˣ) = _
    rw [coe_cartanIdentityComponentWeylEquiv_mk, rhoCoverWeylMap_mk,
      coe_rhoCoverWeylHom, weylConjHom_apply]
    rfl
  let X' : 𝔱 := ⟨(S).adjoint (n : H)⁻¹ X,
    R.adjoint_inv_mem_identityComponentCartan hI hconn hell n X.2⟩
  have hyexp : (π y : H) = (S).exp (X' : (S).lieAlgebra) := by
    have hconj : (π y : H) = (n : H)⁻¹ * (π x : H) * n := by
      apply Subtype.ext
      simp only [coe_rhoCoverCompactCartanProjection, Subgroup.coe_mul, Subgroup.coe_inv]
      change (proj y.1 : D) = (iN n : D)⁻¹ * (proj x.1 : D) * iN n
      rw [show proj y.1 = R.cartanConj 𝔥 (iN n) (proj x.1) from congrArg Prod.fst hp, coe_cartanConj]
    rw [hconj, hxexp]
    change _ = (S).exp ((S).adjoint (n : H)⁻¹ X)
    rw [(S).exp_adjoint_eq, inv_inv]
  have hP' : R.IsCartanPositiveSystem 𝔥 P' := isCartanPositiveSystem_image_normalizerTransport hI hell.1 hP _
  have hsnd := congrArg Prod.snd hp
  apply Units.ext
  change (κ ξ' x : ℂ) = (κ ξ y : ℂ)
  rw [liftIdentityComponentCartanCharacter_of_exp hI hconn hell hP hQ hΔ hξ' x X hxexp,
    liftIdentityComponentCartanCharacter_of_exp hI hconn hell hP hQ hΔ hξ y X' hyexp,
    show y.1.1.2 = _ from hsnd, Units.val_mul, mul_assoc,
    rhoShiftCharacter_of_identityComponent_exp hI hconn hell hP hP' x X hxexp,
    ← Complex.exp_add, LinearMap.sub_apply, weylAct_apply]
  change _ * Complex.exp (lam X' - R.rhoFunctional 𝔥 P (i X)) =
    _ * Complex.exp (R.rhoFunctional 𝔥 P' (i X) - R.rhoFunctional 𝔥 P (i X) +
      (lam X' - R.rhoFunctional 𝔥 P (i X')))
  rw [rhoFunctional_image_normalizerTransport_at_compactCartan hI hconn hell n X]
  change _ = (x.1.1.2 : ℂ) * Complex.exp
    (R.rhoFunctional 𝔥 P (i X') - R.rhoFunctional 𝔥 P (i X) +
      (lam X' - R.rhoFunctional 𝔥 P (i X')))
  ring_nf

end Langlands.RealReductive.RealReductiveGroup
