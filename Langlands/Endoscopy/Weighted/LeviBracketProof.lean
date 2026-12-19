import Langlands.Endoscopy.Weighted.LeviBracket
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.WeightSpaceBracket

/-! # The Levi Lie algebra normalizes the opposite unipotent Lie algebras: proof -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped GroupScheme.Lie.FieldLie

universe u

namespace LeviBracketProof

open GroupScheme

/-- For a cocharacter `χ` of an affine group `G` locally of finite type over a field `k`,
the bracket of a tangent vector of `Z_G(χ)` with a tangent vector of `U_G(χ)` is a tangent
vector of `U_G(χ)`. Tangent vectors of a subgroup functor are the dual-number points of
`Lie(G)` that lie in it (`SubgroupFunctor.lie`). -/
theorem lie_mem_unipotent_lie {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {x y : Additive (lieKernel G k)} (hx : x ∈ (Dynamic.centralizer χ).lie k)
    (hy : y ∈ (Dynamic.unipotent χ).lie k) : ⁅x, y⁆ ∈ (Dynamic.unipotent χ).lie k := by
  -- `Lie Z_G(χ)` is the weight space of weight `0` and `Lie U_G(χ)` the sum of the weight
  -- spaces of positive weight (`dynamicLie`).
  have hx' : x ∈ weightSpace χ (Gm.powerHom _ 0) := ((dynamicLie k G χ x.toMul).1).1 hx
  have hy' : y ∈ ⨆ n : ℕ, weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1)) :=
    ((dynamicLie k G χ y.toMul).2.2).1 hy
  refine ((dynamicLie k G χ (⁅x, y⁆ : Additive (lieKernel G k)).toMul).2.2).2 ?_
  change ⁅x, y⁆ ∈ ⨆ n : ℕ, weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1))
  -- The bracket adds weights (`Lie.lie_mem_weightSpace_add`) and is additive in `y`.
  refine Submodule.iSup_induction _
    (motive := fun y => ⁅x, y⁆ ∈ ⨆ n : ℕ, weightSpace χ (Gm.powerHom _ ((n : ℤ) + 1)))
    hy' (fun n y hy => ?_) ?_ (fun y₁ y₂ h₁ h₂ => ?_)
  · apply Submodule.mem_iSup_of_mem n
    have h := Lie.lie_mem_weightSpace_add χ hx' hy
    rwa [← map_add, zero_add] at h
  · rw [lie_zero]
    exact Submodule.zero_mem _
  · rw [lie_add]
    exact Submodule.add_mem _ h₁ h₂

end LeviBracketProof

open GroupScheme LeviBracketProof in
/-- Proof of `LeviBracketStatement`: for `z` in the Lie algebra of `Z_G(ν)`, the operator
`ad (e z)` maps the images of the Lie algebras of `U_G(ν)` and of `U_G(ν⁻¹)` into themselves. -/
theorem leviBracket : LeviBracketStatement.{u} := by
  intro F _ G _ _ hG ν μ hμ _ _ _ z
  have : Smooth G.X.hom := hG.smooth
  subst hμ
  -- `e z` is a tangent vector of the subgroup functor `Z_G(ν)`.
  have hz : Lie.targetMapLieHom (Dynamic.Affine.centralizerHom ν) F z ∈
      (Dynamic.centralizer ν).lie F := by
    rw [SubgroupFunctor.lie_eq_range _ F (Dynamic.Affine.centralizerHom ν)
      (Dynamic.Affine.isRepresentedBy_centralizerHom ν)]
    exact LinearMap.mem_range.2 ⟨z, rfl⟩
  refine ⟨fun N hN => ?_, fun N hN => ?_⟩
  · rw [← SubgroupFunctor.lie_eq_range _ F (Dynamic.Affine.unipotentHom ν)
      (Dynamic.Affine.isRepresentedBy_unipotentHom ν)] at hN ⊢
    rw [LieAlgebra.ad_apply]
    exact lie_mem_unipotent_lie ν hz hN
  · rw [← SubgroupFunctor.lie_eq_range _ F
      (Dynamic.Affine.unipotentHom (Dynamic.oppositeCocharacter ν))
      (Dynamic.Affine.isRepresentedBy_unipotentHom (Dynamic.oppositeCocharacter ν))] at hN ⊢
    rw [LieAlgebra.ad_apply]
    -- `Z_G(ν)` is contained in `Z_G(ν⁻¹)`, since `ν⁻¹` is `ν` precomposed with `t ↦ t⁻¹`.
    have hz' : Lie.targetMapLieHom (Dynamic.Affine.centralizerHom ν) F z ∈
        (Dynamic.centralizer (Dynamic.oppositeCocharacter ν)).lie F :=
      SubgroupFunctor.lie_mono F (Dynamic.centralizer_le_precomp ν
        (CommGroupScheme.groupHom (Gm.powerHom _ (-1)))) hz
    exact lie_mem_unipotent_lie (Dynamic.oppositeCocharacter ν) hz' hN

end Langlands.Endoscopy.Weighted
