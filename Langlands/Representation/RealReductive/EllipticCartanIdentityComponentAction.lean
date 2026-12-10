import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentRoots
import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentWeyl

/-! # Weyl transport from the compact Cartan of the identity component -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  (hI : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)

local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱₀" => R.zeroCartanSubalgebra hI 𝔥
local notation "𝔱" => identityComponentCartan R₀ 𝔱₀
local notation "e" => cartanEquivFromIdentityComponent R₀ 𝔱₀
local notation "B" => R.cartanSubgroup 𝔥
local notation "T" => compactCartanSubgroup S 𝔱
local notation "N" => Subgroup.normalizer (B : Set D)
local notation "N₁" => weylNormalizer (Subgroup.connectedComponentOfOne H) T
local notation "n₀" => identityComponentCompactNormalizerEquiv R₀ 𝔱₀
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => R.cartanIdentityComponentWeylSubgroup 𝔥

/-- Inclusion of the compact Cartan normalizer in the original Cartan normalizer. -/
def cartanIdentityComponentNormalizerInclusion : N₁ →* N :=
  (compactCartanNormalizerInclusion hI hconn hell).comp (n₀).toMonoidHom

local notation "iN" => R.cartanIdentityComponentNormalizerInclusion hI hconn hell

@[simp]
theorem coe_cartanIdentityComponentNormalizerInclusion (n : N₁) :
    (iN n : D) = ((n : H) : D) := rfl

/-- The compact Weyl quotient for `(⁰G)⁰` is the subgroup of the original Cartan Weyl
quotient represented by elements of `(⁰G)⁰`. -/
def cartanIdentityComponentWeylEquiv : (S).compactWeylGroup 𝔱 ≃* J :=
  ((R₀).identityComponentCompactWeylEquiv 𝔱₀).trans
    (compactCartanWeylGroupEquivIdentityComponent hI hconn hell)

@[simp]
theorem coe_cartanIdentityComponentWeylEquiv_mk (n : N₁) :
    (R.cartanIdentityComponentWeylEquiv hI hconn hell (QuotientGroup.mk n) : W) =
      (iN n : W) := by
  rw [cartanIdentityComponentWeylEquiv, MulEquiv.trans_apply, identityComponentCompactWeylEquiv_mk,
    coe_compactCartanWeylGroupEquivIdentityComponent_mk]
  rfl

variable (𝔥) in
/-- The inclusion from the Cartan in the Lie algebra of `(⁰G)⁰` to the original Cartan. -/
def cartanIdentityComponentLieInclusion : 𝔱 →ₗ⁅ℝ⁆ 𝔥 :=
  (R.zeroCartanInclusion hI 𝔥).comp (e).toLieHom

local notation "i" => R.cartanIdentityComponentLieInclusion hI 𝔥

theorem cartanIdentityComponentRootRestriction_apply (α : 𝔥 →ₗ[ℝ] ℂ) (X : 𝔱) :
    R.cartanIdentityComponentRootRestriction hI 𝔥 α X = α (i X) := rfl

private theorem adjoint_zeroCartan (g : D) (X : (R₀).lieAlgebra) :
    R.zeroLieInclusion hI ((R₀).adjoint g X) =
      R.adjoint (g : G) (R.zeroLieInclusion hI X) :=
  Subtype.ext (coe_adjoint_zeroReductive hI g X)

include hconn hell in
private theorem adjoint_mem_zeroCartan_of_mem_identityComponentNormalizer (n : N₁)
    {X : (R₀).lieAlgebra} (hX : X ∈ 𝔱₀) :
    (R₀).adjoint ((n : H) : D) X ∈ 𝔱₀ := by
  change R.zeroLieInclusion hI ((R₀).adjoint (iN n : D) X) ∈ 𝔥
  rw [R.adjoint_zeroCartan hI]
  exact adjoint_mem_of_conjSubalgebra_eq
    (conjSubalgebra_eq_of_mem_normalizer hI hell.1 (iN n).2) hX

include hconn hell in
theorem adjoint_mem_identityComponentCartan (n : N₁)
    {X : (S).lieAlgebra} (hX : X ∈ 𝔱) :
    (S).adjoint (n : H) X ∈ 𝔱 := by
  change (R₀).identityComponentLieAlgEquiv ((S).adjoint (n : H) X) ∈ 𝔱₀
  rw [identityComponentLieAlgEquiv_adjoint]
  exact R.adjoint_mem_zeroCartan_of_mem_identityComponentNormalizer hI hconn hell n hX

include hconn hell in
theorem adjoint_inv_mem_identityComponentCartan (n : N₁)
    {X : (S).lieAlgebra} (hX : X ∈ 𝔱) :
    (S).adjoint (n : H)⁻¹ X ∈ 𝔱 :=
  R.adjoint_mem_identityComponentCartan hI hconn hell n⁻¹ hX

theorem cartanIdentityComponentLieInclusion_adjoint (n : N₁) (X : 𝔱) :
    ((i ⟨(S).adjoint (n : H) X,
      R.adjoint_mem_identityComponentCartan hI hconn hell n X.2⟩ : 𝔥) : R.lieAlgebra) =
      R.adjoint ((iN n : D) : G) (i X : R.lieAlgebra) := by
  change R.zeroLieInclusion hI ((R₀).identityComponentLieAlgEquiv ((S).adjoint (n : H) X)) =
    R.adjoint ((iN n : D) : G) (R.zeroLieInclusion hI ((R₀).identityComponentLieAlgEquiv X))
  rw [identityComponentLieAlgEquiv_adjoint, R.adjoint_zeroCartan hI]
  rfl

/-- Restriction of forms intertwines the Weyl actions on the two Cartans. -/
theorem cartanIdentityComponentRootRestriction_normalizerTransport (n : N₁)
    (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.cartanIdentityComponentRootRestriction hI 𝔥 (R.normalizerTransport hI hell.1 (iN n) α) =
      (S).weylAct 𝔱 (n : H)
        (fun _ hX => R.adjoint_inv_mem_identityComponentCartan hI hconn hell n hX)
        (R.cartanIdentityComponentRootRestriction hI 𝔥 α) := by
  apply LinearMap.ext
  intro X
  rw [cartanIdentityComponentRootRestriction_apply, normalizerTransport,
    cartanRootTransport_apply, weylAct_apply, cartanIdentityComponentRootRestriction_apply]
  apply congrArg α
  apply Subtype.ext
  rw [coe_cartanAdjointInv]
  exact (R.cartanIdentityComponentLieInclusion_adjoint hI hconn hell n⁻¹ X).symm

/-- The determinants of the adjoint actions on the two Cartans coincide. -/
theorem det_adjoint_restrict_cartanIdentityComponent (n : N₁)
    (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint ((iN n : D) : G) X ∈ 𝔥.toSubmodule) :
    LinearMap.det ((R.adjoint ((iN n : D) : G)).toLinearMap.restrict hn) =
      LinearMap.det (((S).adjoint (n : H)).toLinearMap.restrict
        (fun _ hX => R.adjoint_mem_identityComponentCartan hI hconn hell n hX)) := by
  have hn₀ : ∀ X ∈ (𝔱₀).toSubmodule, (R₀).adjoint (iN n : D) X ∈ (𝔱₀).toSubmodule :=
    fun _ hX => R.adjoint_mem_zeroCartan_of_mem_identityComponentNormalizer hI hconn hell n hX
  rw [det_adjoint_restrict_eq_zeroReductive hI
    (fun X => ⟨R.zeroCartanInclusion hI 𝔥 X, rfl⟩)
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI hell.1.1) hell.1.1 (iN n : D) hn hn₀]
  let a := ((S).adjoint (n : H)).toLinearMap.restrict
    (fun _ hX => R.adjoint_mem_identityComponentCartan hI hconn hell n hX)
  let b := ((R₀).adjoint (iN n : D)).toLinearMap.restrict hn₀
  have he (X : 𝔱) : e (a X) = b (e X) := by
    apply Subtype.ext
    exact (R₀).identityComponentLieAlgEquiv_adjoint (n : H) X
  have hb : b = (e).toLinearEquiv.conj a := by
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := (e).toLinearEquiv.surjective X
    rw [LinearEquiv.conj_apply_apply, (e).toLinearEquiv.symm_apply_apply]
    exact (he Y).symm
  change b.det = a.det
  rw [hb, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end Langlands.RealReductive.RealReductiveGroup
