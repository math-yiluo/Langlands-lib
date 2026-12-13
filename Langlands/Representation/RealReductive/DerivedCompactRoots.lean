import Langlands.Representation.RealReductive.DerivedCompactCartan
import Langlands.Representation.RealReductive.CompactLieTraceCasimir

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]
open scoped TensorProduct

local notation "S" => R.derivedReductive
local notation "𝔡" => R.derivedReductive.lieAlgebra

/-- Complexification of the derived Lie inclusion. -/
def derivedComplexInclusion : (S).complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra :=
  R.derivedInclusion.toLinearMap.baseChange ℂ

/-- Complexification of the projection along the Lie centre. -/
def derivedComplexProjection : R.complexLieAlgebra →ₗ[ℂ] (S).complexLieAlgebra :=
  R.derivedProjection.toLinearMap.baseChange ℂ

local notation "ι" => R.derivedComplexInclusion
local notation "πD" => R.derivedComplexProjection

@[simp] theorem derivedComplexInclusion_tmul (a : ℂ) (X : 𝔡) :
    ι (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] R.derivedInclusion X := rfl

@[simp] theorem derivedComplexProjection_tmul (a : ℂ) (X : R.lieAlgebra) :
    πD (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] R.derivedProjection X := rfl

theorem derivedComplexProjection_inclusion (Y : (S).complexLieAlgebra) : πD (ι Y) = Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul a X => rw [R.derivedComplexInclusion_tmul, R.derivedComplexProjection_tmul,
      R.derivedProjection_inclusion X]
  | add X Y hX hY => rw [map_add, map_add, hX, hY]

theorem derivedComplexInclusion_injective : Function.Injective ι :=
  Function.LeftInverse.injective (g := πD) R.derivedComplexProjection_inclusion

private theorem lie_derivedProjection (X Y : R.lieAlgebra) :
    ⁅X, R.derivedInclusion (R.derivedProjection Y)⁆ = ⁅X,Y⁆ := by
  have he := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp
    (R.derivedProjection_remainder Y) X
  rw [lie_sub, sub_eq_zero] at he
  exact he.symm

private theorem derivedComplexInclusion_lie (X : R.lieAlgebra) (Y : (S).complexLieAlgebra) :
    ι ⁅(1 : ℂ) ⊗ₜ[ℝ] R.derivedProjection X, Y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] X, ι Y⁆ := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Y =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, R.derivedComplexInclusion_tmul,
      R.derivedComplexInclusion_tmul, LieAlgebra.ExtendScalars.bracket_tmul, LieHom.map_lie,
      ← lie_skew, R.lie_derivedProjection, lie_skew]
  | add Y Z hY hZ =>
    rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] R.derivedProjection X) Y Z, map_add, hY, hZ, map_add,
      lie_add ((1 : ℂ) ⊗ₜ[ℝ] X) (ι Y) (ι Z)]

private theorem derivedComplexProjection_lie (X : R.lieAlgebra) (Y : R.complexLieAlgebra) :
    ι (πD ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆) = ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆ := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Y =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, R.derivedComplexProjection_tmul,
      R.derivedComplexInclusion_tmul, LieHom.map_lie, LieHom.map_lie, R.lie_derivedProjection,
      ← lie_skew, R.lie_derivedProjection, lie_skew]
  | add Y Z hY hZ =>
    rw [lie_add ((1 : ℂ) ⊗ₜ[ℝ] X) Y Z, map_add, map_add, hY, hZ]

theorem complexAdjoint_derivedComplexInclusion (d : commutator G) (Y : (S).complexLieAlgebra) :
    R.complexAdjoint d (ι Y) = ι ((S).complexAdjoint d Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul a Y => simp only [derivedComplexInclusion_tmul, complexAdjoint_tmul,
      R.adjoint_derivedInclusion]
  | add Y Z hY hZ => rw [map_add, map_add, map_add, map_add, hY, hZ]

theorem derivedComplexInclusion_mem_kAlgebra (Y : (S).complexLieAlgebra) :
    ι Y ∈ R.kAlgebra ↔ Y ∈ (S).kAlgebra := by
  have he : R.complexLieCartan (ι Y) = ι ((S).complexLieCartan Y) := by
    induction Y using TensorProduct.inductionOn with
    | tmul a Y => rfl
    | add Y Z hY hZ => rw [map_add, map_add, map_add, map_add, hY, hZ]
  rw [R.mem_kAlgebra_iff_complexLieCartan, (S).mem_kAlgebra_iff_complexLieCartan,
    he, R.derivedComplexInclusion_injective.eq_iff]

variable {t : LieSubalgebra ℝ R.lieAlgebra} (h : R.IsCompactCartan t)
local notation "𝔟" => R.derivedCompactCartan t
local notation "p" => R.derivedCompactProjection h

private theorem derivedCompact_comp_ne_zero {α : 𝔟 →ₗ[ℝ] ℂ} (ha : α ≠ 0) :
    α.comp p ≠ 0 := by
  intro he
  apply ha
  ext X
  simpa only [LinearMap.comp_apply, R.derivedCompactProjection_inclusion, LinearMap.zero_apply]
    using LinearMap.congr_fun he (R.derivedCompactInclusion t X)

theorem derivedComplexInclusion_mem_rootSpace (α : 𝔟 →ₗ[ℝ] ℂ) (Y : (S).complexLieAlgebra) :
    ι Y ∈ R.rootSpace t (α.comp p) ↔ Y ∈ (S).rootSpace 𝔟 α := by
  rw [R.mem_rootSpace, (S).mem_rootSpace]
  constructor
  · intro hy X
    have he := hy (R.derivedCompactInclusion t X)
    rw [LinearMap.comp_apply, R.derivedCompactProjection_inclusion,
      ← R.derivedComplexInclusion_lie] at he
    apply R.derivedComplexInclusion_injective
    rw [map_smul]
    change ι ⁅(1 : ℂ) ⊗ₜ[ℝ] (p (R.derivedCompactInclusion t X) : 𝔡), Y⁆ = _ at he
    rwa [R.derivedCompactProjection_inclusion] at he
  · intro hy X
    rw [← R.derivedComplexInclusion_lie, LinearMap.comp_apply, ← map_smul]
    exact congrArg ι (hy (p X))

theorem derivedCompact_rootSpace (α : 𝔟 →ₗ[ℝ] ℂ) (ha : α ≠ 0) :
    ((S).rootSpace 𝔟 α).map ι = R.rootSpace t (α.comp p) := by
  apply le_antisymm
  · rintro _ ⟨Y,hy,rfl⟩
    exact (R.derivedComplexInclusion_mem_rootSpace h α Y).mpr hy
  · intro Y hy
    obtain ⟨X,hx⟩ : ∃ X, (α.comp p) X ≠ 0 := by
      by_contra! hn
      exact R.derivedCompact_comp_ne_zero h ha (LinearMap.ext hn)
    have he := R.derivedComplexProjection_lie X Y
    rw [(R.mem_rootSpace t).mp hy X, map_smul, map_smul] at he
    have he' := smul_right_injective _ hx he
    refine ⟨πD Y, ?_, he'⟩
    apply (R.derivedComplexInclusion_mem_rootSpace h α (πD Y)).mp
    rwa [he']

theorem derivedCompact_root_iff (α : 𝔟 →ₗ[ℝ] ℂ) :
    R.IsRoot t (α.comp p) ↔ (S).IsRoot 𝔟 α := by
  constructor
  · rintro ⟨hne,hr⟩
    have ha : α ≠ 0 := fun he => hne (by rw [he, LinearMap.zero_comp])
    exact ⟨ha, fun he => hr (by rw [← R.derivedCompact_rootSpace h α ha, he, Submodule.map_bot])⟩
  · rintro ⟨ha,hr⟩
    refine ⟨R.derivedCompact_comp_ne_zero h ha, ?_⟩
    rw [← R.derivedCompact_rootSpace h α ha]
    intro he
    apply hr
    apply Submodule.map_injective_of_injective R.derivedComplexInclusion_injective
    rw [he, Submodule.map_bot]

theorem derivedCompact_roots_image (β : t →ₗ[ℝ] ℂ) (hb : R.IsRoot t β) :
    ∃ α : 𝔟 →ₗ[ℝ] ℂ, β = α.comp p := by
  refine ⟨β.comp (R.derivedCompactInclusion t), ?_⟩
  ext X
  have he := R.root_apply_eq_zero_of_mem_center hb (X - R.derivedCompactInclusion t (p X))
    (R.derivedProjection_remainder X)
  rw [map_sub, sub_eq_zero] at he
  exact he

theorem derivedCompact_compactRoot_iff (α : 𝔟 →ₗ[ℝ] ℂ) :
    R.IsCompactRoot t (α.comp p) ↔ (S).IsCompactRoot 𝔟 α := by
  rw [IsCompactRoot, IsCompactRoot, R.derivedCompact_root_iff h]
  refine and_congr_right fun ha => ?_
  rw [← R.derivedCompact_rootSpace h α ha.1, Submodule.map_le_iff_le_comap]
  exact ⟨fun hk Y hy => (R.derivedComplexInclusion_mem_kAlgebra Y).mp (hk hy),
    fun hk Y hy => (R.derivedComplexInclusion_mem_kAlgebra Y).mpr (hk hy)⟩

end Langlands.RealReductive.RealReductiveGroup
