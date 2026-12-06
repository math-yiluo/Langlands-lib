import Langlands.Algebra.RankOneEnvelopingGeneration
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! # Finitely many simple types in a Noetherian enveloping module -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe h

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ

theorem isScalarTower_representationModule (π : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    letI := representationModule π
    IsScalarTower ℂ (U g) V := by
  let := representationModule π
  apply IsScalarTower.of_algebraMap_smul
  intro c v
  change lift ℂ π (algebraMap ℂ (U g) c) v = c • v
  rw [AlgHom.commutes]
  rfl

theorem simpleModule_of_irreducibleLie (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hπ : IsIrreducibleLieRepresentation π) :
    letI := representationModule π
    IsSimpleModule (U g) V := by
  let := representationModule π
  let : IsScalarTower ℂ (U g) V := isScalarTower_representationModule π
  let : Nontrivial V := hπ.1
  apply (isSimpleModule_iff (U g) V).mpr
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  have hs : ∀ X w, w ∈ S.restrictScalars ℂ → π X w ∈ S.restrictScalars ℂ := by
    intro X v hv
    have h := S.smul_mem (ι ℂ X) (show v ∈ S from hv)
    change lift ℂ π (ι ℂ X) v ∈ S at h
    rwa [lift_ι_apply] at h
  rcases hπ.2 _ hs with h | h
  · left
    exact Submodule.restrictScalars_injective ℂ (U g) V
      (h.trans (Submodule.restrictScalars_bot ℂ (U g) V).symm)
  · right
    exact Submodule.restrictScalars_injective ℂ (U g) V
      (h.trans (Submodule.restrictScalars_top ℂ (U g) V).symm)

/-- Extend a linear Lie intertwiner to the actions of the enveloping algebra. -/
def representationIntertwiner (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ X v, f (π X v) = δ X (f v)) :
    letI := representationModule π
    letI := representationModule δ
    V →ₗ[U g] W := by
  let := representationModule π
  let := representationModule δ
  refine ⟨f.toAddHom, fun u v => ?_⟩
  change f (lift ℂ π u v) = lift ℂ δ u (f v)
  induction u using envInduction generalizing v with
  | algebraMap c => simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι X => simpa only [lift_ι_apply] using hf X v
  | mul u w hu hw => simp only [map_mul, Module.End.mul_apply, hu, hw]
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]

@[simp] theorem representationIntertwiner_apply (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ X v, f (π X v) = δ X (f v)) (v : V) :
    representationIntertwiner π δ f hf v = f v := rfl

variable (g)

/-- An irreducible Lie representation of a specified carrier universe
embedded in a module over the enveloping algebra. -/
structure SimpleLieEmbedding (A : Type*) [AddCommGroup A] [Module (U g) A] where
  Space : Type h
  [addCommGroup : AddCommGroup Space]
  [module : Module ℂ Space]
  lie : g →ₗ⁅ℂ⁆ Module.End ℂ Space
  irreducible : IsIrreducibleLieRepresentation lie
  embed : letI := representationModule lie; Space →ₗ[U g] A
  injective_embed : Function.Injective embed

attribute [instance] SimpleLieEmbedding.addCommGroup SimpleLieEmbedding.module

namespace SimpleLieEmbedding

variable {g} {A : Type*} [AddCommGroup A] [Module (U g) A]

private def component (B : SimpleLieEmbedding.{h} g A) : isotypicComponents (U g) A := by
  let := representationModule B.lie
  let := simpleModule_of_irreducibleLie B.lie B.irreducible
  let := IsSimpleModule.congr (LinearEquiv.ofInjective B.embed B.injective_embed).symm
  exact ⟨isotypicComponent (U g) A B.embed.range, B.embed.range, inferInstance, rfl⟩

private theorem equivalent_of_component_eq (B C : SimpleLieEmbedding.{h} g A)
    (h : component B = component C) :
    ∃ e : B.Space ≃ₗ[ℂ] C.Space, ∀ X v, e (B.lie X v) = C.lie X (e v) := by
  let := representationModule B.lie
  let := representationModule C.lie
  let := isScalarTower_representationModule B.lie
  let := isScalarTower_representationModule C.lie
  let := simpleModule_of_irreducibleLie B.lie B.irreducible
  let := simpleModule_of_irreducibleLie C.lie C.irreducible
  let eB := LinearEquiv.ofInjective B.embed B.injective_embed
  let eC := LinearEquiv.ofInjective C.embed C.injective_embed
  let := IsSimpleModule.congr eB.symm
  let := IsSimpleModule.congr eC.symm
  have he : isotypicComponent (U g) A B.embed.range = isotypicComponent (U g) A C.embed.range :=
    congrArg Subtype.val h
  obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent (U g) A C.embed.range) B.embed.range
    (he ▸ B.embed.range.le_isotypicComponent)
  let F := eB.trans (f.trans eC.symm)
  refine ⟨F.restrictScalars ℂ, fun X v => ?_⟩
  have h := F.map_smul (ι ℂ X) v
  change F (lift ℂ B.lie (ι ℂ X) v) = lift ℂ C.lie (ι ℂ X) (F v) at h
  rwa [lift_ι_apply, lift_ι_apply] at h

/-- A Noetherian enveloping module contains only finitely many Lie
isomorphism classes of simple embedded representations in a fixed universe. -/
theorem exists_finite_cover [IsNoetherian (U g) A] :
    ∃ (m : ℕ) (B : Fin m → SimpleLieEmbedding.{h} g A),
      ∀ C : SimpleLieEmbedding.{h} g A, ∃ (i : Fin m) (e : C.Space ≃ₗ[ℂ] (B i).Space),
        ∀ X v, e (C.lie X v) = (B i).lie X (e v) := by
  let L := Set.range (component : SimpleLieEmbedding.{h} g A → isotypicComponents (U g) A)
  let : Fintype L := Fintype.ofFinite L
  let label := (Fintype.equivFin L).symm
  let B (i : Fin (Fintype.card L)) := (label i).2.choose
  refine ⟨_, B, fun C => ?_⟩
  let c : L := ⟨component C, ⟨C, rfl⟩⟩
  let i := label.symm c
  have hb : component (B i) = component C := by
    have h : label i = c := label.apply_symm_apply c
    exact (label i).2.choose_spec.trans (congrArg Subtype.val h)
  obtain ⟨e, he⟩ := equivalent_of_component_eq C (B i) hb.symm
  exact ⟨i, e, he⟩

end SimpleLieEmbedding

end Langlands.Algebra.UniversalEnveloping
