import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.ZeroReductiveCompactCartan

/-! # Elliptic Cartan roots and denominator factors on the identity component -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

section IdentityComponent

local notation "R₁" => RealReductiveGroup.identityComponent R

/-- The Lie algebra identification for the identity component, extended to complex scalars. -/
def identityComponentComplexLieEquiv : (R₁).complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  { R.identityComponentLieAlgEquiv.toLinearEquiv.baseChange ℝ ℂ _ _ with
    map_lie' {X Y} := by
      let e := R.identityComponentLieAlgEquiv.toLinearEquiv.baseChange ℝ ℂ _ _
      let f := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) R.identityComponentLieAlgEquiv.toLieHom
      have he (Z : (R₁).complexLieAlgebra) : e Z = f Z := by
        induction Z using TensorProduct.inductionOn with
        | tmul a Z => rfl
        | add Z W hZ hW => rw [map_add, map_add, hZ, hW]
      change e ⁅X, Y⁆ = ⁅e X, e Y⁆
      rw [he, he, he, LieHom.map_lie] }

@[simp]
theorem identityComponentComplexLieEquiv_tmul (a : ℂ) (X : (R₁).lieAlgebra) :
    R.identityComponentComplexLieEquiv (a ⊗ₜ[ℝ] X) =
      a ⊗ₜ[ℝ] R.identityComponentLieAlgEquiv X := rfl

theorem identityComponentComplexLieEquiv_adjoint (g : Subgroup.connectedComponentOfOne G)
    (Y : (R₁).complexLieAlgebra) :
    R.identityComponentComplexLieEquiv ((R₁).complexAdjoint g Y) =
      R.complexAdjoint (g : G) (R.identityComponentComplexLieEquiv Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul a X =>
    simp only [complexAdjoint_tmul, identityComponentComplexLieEquiv_tmul,
      identityComponentLieAlgEquiv_adjoint]
  | add X Y hX hY => simp only [map_add, hX, hY]

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "𝔱₁" => R.identityComponentCartan 𝔱
local notation "e" => R.cartanEquivFromIdentityComponent 𝔱

theorem identityComponentComplexLieEquiv_mem_rootSpace_iff (α : 𝔱 →ₗ[ℝ] ℂ)
    (Y : (R₁).complexLieAlgebra) :
    R.identityComponentComplexLieEquiv Y ∈ R.rootSpace 𝔱 α ↔
      Y ∈ (R₁).rootSpace 𝔱₁ (α.comp (e).toLinearEquiv.toLinearMap) := by
  rw [mem_rootSpace, mem_rootSpace]
  have compare (X : 𝔱₁) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] ((e X : 𝔱) : R.lieAlgebra), R.identityComponentComplexLieEquiv Y⁆ =
          α (e X) • R.identityComponentComplexLieEquiv Y ↔
        ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (R₁).lieAlgebra), Y⁆ = α (e X) • Y := by
    rw [← R.identityComponentComplexLieEquiv.injective.eq_iff]
    change _ ↔ R.identityComponentComplexLieEquiv
      ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (R₁).lieAlgebra), Y⁆ =
        R.identityComponentComplexLieEquiv (α (e X) • Y)
    rw [map_smul, LieEquiv.map_lie, identityComponentComplexLieEquiv_tmul]
    rfl
  constructor
  · intro h X
    exact (compare X).mp (h (e X))
  · intro h X
    obtain ⟨X, rfl⟩ := (e).surjective X
    exact (compare X).mpr (h X)

theorem isRoot_identityComponentCartan_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    (R₁).IsRoot 𝔱₁ (α.comp (e).toLinearEquiv.toLinearMap) ↔ R.IsRoot 𝔱 α := by
  have hzero : α.comp (e).toLinearEquiv.toLinearMap = 0 ↔ α = 0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro X
      obtain ⟨X, rfl⟩ := (e).surjective X
      exact LinearMap.congr_fun h X
    · rintro rfl
      exact LinearMap.zero_comp _
  simp only [IsRoot, ne_eq, hzero, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨hα, Y, hY, hY0⟩
    exact ⟨hα, R.identityComponentComplexLieEquiv Y,
      (R.identityComponentComplexLieEquiv_mem_rootSpace_iff 𝔱 α Y).mpr hY,
      fun h => hY0 (R.identityComponentComplexLieEquiv.injective
        (h.trans (map_zero R.identityComponentComplexLieEquiv).symm))⟩
  · rintro ⟨hα, Y, hY, hY0⟩
    obtain ⟨Z, rfl⟩ := R.identityComponentComplexLieEquiv.surjective Y
    exact ⟨hα, Z, (R.identityComponentComplexLieEquiv_mem_rootSpace_iff 𝔱 α Z).mp hY,
      fun h => hY0 (by rw [h, map_zero])⟩

end IdentityComponent

variable (hI : R.IsInnerType) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱₀" => R.zeroCartanSubalgebra hI 𝔥
local notation "𝔱" => identityComponentCartan R₀ 𝔱₀
local notation "e" => cartanEquivFromIdentityComponent R₀ 𝔱₀

/-- Restriction of forms on the original Cartan to the Cartan in `(⁰G)⁰`. -/
def cartanIdentityComponentRootRestriction :
    (𝔥 →ₗ[ℝ] ℂ) →ₗ[ℝ] (𝔱 →ₗ[ℝ] ℂ) :=
  (LinearMap.lcomp ℝ ℂ (e).toLinearEquiv.toLinearMap).comp (R.zeroCartanRootRestriction hI 𝔥)

local notation "res" => R.cartanIdentityComponentRootRestriction hI 𝔥

/-- Cartan roots of `𝔤` and roots of the compact Cartan in `(⁰𝔤)_ℂ` correspond by restriction. -/
def cartanIdentityComponentRootEquiv (hh : R.IsCartanSubalgebra 𝔥) :
    {α : 𝔥 →ₗ[ℝ] ℂ // R.IsCartanRoot 𝔥 α} ≃ {β : 𝔱 →ₗ[ℝ] ℂ // (S).IsRoot 𝔱 β} where
  toFun α := ⟨res α.1, ((R₀).isRoot_identityComponentCartan_iff 𝔱₀ _).mpr
    (R.isCartanRoot_zeroCartanRootRestriction hI hh α.2)⟩
  invFun β := ⟨(β.1.comp (e).symm.toLinearEquiv.toLinearMap).comp
      (R.zeroCartanProjection hI hh),
    (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh _).mpr
      (((R₀).isRoot_identityComponentCartan_iff 𝔱₀
        (β.1.comp (e).symm.toLinearEquiv.toLinearMap)).mp (by
          convert β.2 using 1
          exact LinearMap.ext fun X => congrArg β.1 ((e).symm_apply_apply X)))⟩
  left_inv α := by
    apply Subtype.ext
    apply LinearMap.ext
    intro X
    change (R.zeroCartanRootRestriction hI 𝔥 α.1)
      (e ((e).symm (R.zeroCartanProjection hI hh X))) = α.1 X
    rw [(e).apply_symm_apply]
    exact (LinearMap.congr_fun (R.cartanRoot_eq_comp_zeroCartanProjection hI hh α.2) X).symm
  right_inv β := by
    apply Subtype.ext
    apply LinearMap.ext
    intro X
    change β.1 ((e).symm (R.zeroCartanProjection hI hh
      (R.zeroCartanInclusion hI 𝔥 (e X)))) = β.1 X
    rw [R.zeroCartanProjection_inclusion, (e).symm_apply_apply]

theorem cartanIdentityComponentRootRestriction_injOn (hh : R.IsCartanSubalgebra 𝔥) :
    Set.InjOn res {α | R.IsCartanRoot 𝔥 α} := by
  intro α hα β hβ h
  exact congrArg Subtype.val
    ((R.cartanIdentityComponentRootEquiv hI 𝔥 hh).injective
      (Subtype.ext h : R.cartanIdentityComponentRootEquiv hI 𝔥 hh ⟨α, hα⟩ =
        R.cartanIdentityComponentRootEquiv hI 𝔥 hh ⟨β, hβ⟩))

local notation "B" => R.cartanSubgroup 𝔥
local notation "T" => compactCartanSubgroup S 𝔱

/-- The compact Cartan on `(⁰G)⁰` maps into the original Cartan subgroup by inclusion. -/
def cartanIdentityComponentInclusion (hh : R.IsCartanSubalgebra 𝔥) : T →* B :=
  (Subgroup.inclusion (show (R₀).compactCartanSubgroup 𝔱₀ ≤ B by
    rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hh]
    exact inf_le_left)).comp ((R₀).compactCartanEquivFromIdentityComponent 𝔱₀).toMonoidHom

@[simp]
theorem coe_cartanIdentityComponentInclusion (hh : R.IsCartanSubalgebra 𝔥) (b : T) :
    (R.cartanIdentityComponentInclusion hI 𝔥 hh b : R.zeroGroup) =
      ((b : Subgroup.connectedComponentOfOne R.zeroGroup) : R.zeroGroup) := rfl

/-- A compact Cartan element acts on the restricted negative-root space by the inverse of the
original positive-root character. -/
theorem eq_inv_cartanRootCharacter_of_identityComponent_rootSpace
    (hh : R.IsThetaStableCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 (-α))
    (b : T) {c : ℂ} (hc : ∀ Y ∈ (S).rootSpace 𝔱 (-res α),
      (S).complexAdjoint (b : Subgroup.connectedComponentOfOne R.zeroGroup) Y = c • Y) :
    c = (((R.cartanRootCharacter 𝔥 α (R.cartanIdentityComponentInclusion hI 𝔥 hh.1 b))⁻¹ :
      ℂˣ) : ℂ) := by
  rw [← cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh)]
  refine eq_cartanRootCharacter_of_rootSpace hI
    (fun X => ⟨R.zeroCartanInclusion hI 𝔥 X, rfl⟩)
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI hh.1) hh.1 hα
    (R.finrank_cartanRootSpace_eq_one hh hα) _ ?_
  intro Y hY
  obtain ⟨Z, rfl⟩ := (R₀).identityComponentComplexLieEquiv.surjective Y
  have hZ := ((R₀).identityComponentComplexLieEquiv_mem_rootSpace_iff 𝔱₀
    (R.zeroCartanRootRestriction hI 𝔥 (-α)) Z).mp hY
  change Z ∈ (S).rootSpace 𝔱 (res (-α)) at hZ
  rw [map_neg] at hZ
  have h := congrArg (R₀).identityComponentComplexLieEquiv (hc Z hZ)
  rwa [identityComponentComplexLieEquiv_adjoint, map_smul] at h

/-- The product of the connected formula's negative-root factors is the product part of the
original Weyl denominator restricted to the compact Cartan. -/
theorem identityComponent_rootCharacter_prod (hh : R.IsThetaStableCartan 𝔥)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = res '' (P : Set (𝔥 →ₗ[ℝ] ℂ)))
    (ζ : (𝔱 →ₗ[ℝ] ℂ) → (T →* ℂˣ))
    (hζ : ∀ β ∈ Δ, ∀ b : T, ∀ Y ∈ (S).rootSpace 𝔱 (-β),
      (S).complexAdjoint (b : Subgroup.connectedComponentOfOne R.zeroGroup) Y =
        (ζ β b : ℂ) • Y) (b : T) :
    ∏ᶠ β ∈ Δ, (1 - (ζ β b : ℂ)) =
      ∏ α ∈ P, (1 - (((R.cartanRootCharacter 𝔥 α
        (R.cartanIdentityComponentInclusion hI 𝔥 hh.1 b))⁻¹ : ℂˣ) : ℂ)) := by
  classical
  have himage : Δ = (P.image res : Set (𝔱 →ₗ[ℝ] ℂ)) := by rw [hΔ, Finset.coe_image]
  have hinj : Set.InjOn res (P : Set (𝔥 →ₗ[ℝ] ℂ)) :=
    (R.cartanIdentityComponentRootRestriction_injOn hI 𝔥 hh.1).mono fun _ h => hP.isCartanRoot h
  rw [himage, finprod_mem_coe_finset, Finset.prod_image hinj]
  refine Finset.prod_congr rfl fun α hα => congrArg (fun z : ℂ => 1 - z) ?_
  have hneg : R.IsCartanRoot 𝔥 (-α) :=
    (hP.1 (-α)).mpr (Or.inr (by simpa only [neg_neg] using hα))
  have hmem : res α ∈ Δ := hΔ.symm ▸ Set.mem_image_of_mem res hα
  exact R.eq_inv_cartanRootCharacter_of_identityComponent_rootSpace hI 𝔥 hh hneg b
    (hζ _ hmem b)

end Langlands.RealReductive.RealReductiveGroup
