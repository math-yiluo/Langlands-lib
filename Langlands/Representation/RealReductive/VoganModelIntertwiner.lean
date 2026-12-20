import Langlands.Representation.RealReductive.VoganCompactLog
import Langlands.Representation.RealReductive.VoganLeviHighest

/-! # Exponentiating a twisted compact Levi intertwiner -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
open scoped TensorProduct
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

private theorem exp_intertwines {J : Type v} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] {S : RealReductiveGroup A J}
    (μ : VoganCompactType.{u,v,w} R) (τ : VoganCompactType.{u,v,z} S)
    (X : R.realKAlgebra) (Y : S.realKAlgebra) (b : ℂ)
    (f : μ.module.Space →ₗ[ℂ] τ.module.Space)
    (hf : ∀ v, f (μ.compactDifferential X v + b • v) = τ.compactDifferential Y (f v))
    (v : μ.module.Space) :
    Complex.exp b • f (μ.module.groupAction (R.maximalCompactOneParameter X.property 1) v) =
      τ.module.groupAction (S.maximalCompactOneParameter Y.property 1) (f v) := by
  have := μ.finite
  let F := Complex.exp b • (f ∘ₗ μ.module.groupAction (R.maximalCompactOneParameter X.property 1)) -
    τ.module.groupAction (S.maximalCompactOneParameter Y.property 1) ∘ₗ f
  suffices ⊤ ≤ LinearMap.ker F from
    sub_eq_zero.mp (LinearMap.mem_ker.mp (this (show v ∈ (⊤ : Submodule ℂ _) from trivial)))
  rw [← (μ.semisimple_differential X).iSup_eigenspace_eq_top]
  refine iSup_le fun a x hx => ?_
  rw [Module.End.mem_eigenspace_iff] at hx
  have hm := μ.action_of_eigen X x a (by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hx,sub_self]) 1
  have ht := τ.action_of_eigen Y (f x) (b + a) (by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,← hf,hx,add_comm,
      ← add_smul,map_smul,sub_self]) 1
  simp only [LinearMap.mem_ker,F,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    hm,ht,Complex.ofReal_one,one_mul,map_smul,smul_smul,Complex.exp_add,sub_self]

namespace RealReductiveGroup
local notation "C" => R.compactModel

variable (R) in
/-- A real compact tangent vector in the model on the identity component. -/
def modelRealK (X : R.realKAlgebra) : (C).realKAlgebra :=
  ⟨R.compactModelReal.symm X,by rw [R.compactModel_realKAlgebra]; trivial⟩

theorem modelPairLie_tmul (X : R.realKAlgebra) :
    R.modelPairLie (R.compactTmul 1 X) = (C).compactTmul 1 (R.modelRealK X) := by
  apply Subtype.ext
  apply R.compactModelComplex.injective
  change R.compactModelComplex (R.compactModelComplex.symm _) =
    R.compactModelComplex ((1 : ℂ) ⊗ₜ[ℝ] R.compactModelReal.symm X)
  rw [LieEquiv.apply_symm_apply,compactModelComplex_tmul,LieEquiv.apply_symm_apply]

theorem modelRealK_oneParameter (X : R.realKAlgebra) :
    ((C).maximalCompactOneParameter (R.modelRealK X).property 1).val.val =
      R.maximalCompactOneParameter X.property 1 := by
  apply Subtype.ext
  apply R.toUnits_injective
  apply Units.ext
  change ((C).toUnits ((C).exp ((1 : ℝ) • R.compactModelReal.symm X)) : A) =
    (R.toUnits (R.exp ((1 : ℝ) • X.val)) : A)
  rw [(C).coe_toUnits_exp,R.coe_toUnits_exp,one_smul,one_smul,
    ← R.compactModelReal_val,LieEquiv.apply_symm_apply]

end RealReductiveGroup
namespace VoganThetaParabolic
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
local notation "C" => R.compactModel
local notation "L" => Q.levi.group

theorem HasRootGeometry.model_intertwines (h : Q.HasRootGeometry γ.cartan γ.weight)
    (μ : VoganCompactType.{u,v,w} (L)) (τ : VoganCompactType.{u,v,z} (C))
    (f : μ.module.Space →ₗ[ℂ] τ.module.Space)
    (hf : ∀ X v, f (Q.transferLie μ X v) =
      τ.module.lieAction (R.modelPairLie (Q.compactLieInclusion X)) (f v))
    (k : (L).maximalCompact) (s : (C).maximalCompact)
    (hs : s.val.val = Q.levi.compactInclusion k) (v : μ.module.Space) :
    Q.transferDeterminant k • f (μ.module.groupAction k v) = τ.module.groupAction s (f v) := by
  obtain ⟨X,rfl⟩ := h.exists_parameter (k := k) (show Q.levi.compactInclusion k ∈
    Subgroup.connectedComponentOfOne R.maximalCompact from hs ▸ s.val.property)
  have he : s = (C).maximalCompactOneParameter (R.modelRealK (Q.realCompactInclusion X)).property 1 := by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hs,Q.compactInclusion_oneParameter,modelRealK_oneParameter]
  rw [he,Q.transferDeterminant_exp]
  refine exp_intertwines μ τ X (R.modelRealK (Q.realCompactInclusion X)) _ f (fun x => ?_) v
  unfold VoganCompactType.compactDifferential
  rw [← modelPairLie_tmul]
  exact hf ((L).compactTmul 1 X) x

end VoganThetaParabolic
end Langlands.RealReductive
