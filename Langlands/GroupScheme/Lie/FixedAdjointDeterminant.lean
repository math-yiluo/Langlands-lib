import Langlands.Algebra.FixedAdjointTrace
import Langlands.GroupScheme.Rational.LeviRadicalTrace
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Trivial adjoint determinant from a fixed Lie algebra -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

attribute [local instance] kernelLieRingOfField kernelLieAlgebraOfField

variable {k : Type u} [Field k] [CharZero k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine H.X.left]
  [LocallyOfFiniteType H.X.hom]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

omit [CharZero k] in
/-- The differential of the adjoint determinant vanishes when all adjoint traces vanish. -/
private theorem comp_adjointDeterminant_eq_one (y : Additive (lieKernel H k))
    (hy : LinearMap.trace k (Additive (lieKernel H k))
      (LieAlgebra.ad k (Additive (lieKernel H k)) y) = 0) :
    y.toMul.val ≫ (adjointDeterminantCharacter H).toMul.hom.hom = 1 := by
  let c := finiteCoordinates H
  let A := CommAlgCat.of (CommRingCat.of k) (DualNumber k)
  let a := AutomorphicAction.conjugation (𝟙 H)
  let g : H.affinePoints A := y.toMul.val
  have hred : H.affinePointMap
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of k) k k)) g = 1 :=
    y.toMul.property
  have hfst : ((a.coordinateMatrix c A g).val).map
      (TrivSqZeroExt.fst : DualNumber k → k) = 1 := by
    have hnat := a.coordinateMatrix_naturality c
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of k) k k)) g
    rw [hred, map_one] at hnat
    ext i j
    have h := congrArg (fun M : GL (Fin (Module.finrank k (Additive (lieKernel H k)))) k =>
      M.val i j) hnat
    simp only [Matrix.GeneralLinearGroup.map_apply] at h
    rw [Matrix.map_apply]
    exact h.symm.trans (by simp)
  have hd := Langlands.Algebra.DualNumberDeterminant.det_eq_of_map_fst_eq_one _ hfst
  have hsnd : Matrix.trace (((a.coordinateMatrix c A g).val).map
      (TrivSqZeroExt.snd : DualNumber k → k)) = 0 := by
    exact (congrArg Matrix.trace (coordinateMatrix_conjugation_snd c k y.toMul)).trans
      ((trace_toEnd_eq_trace_kernelDifferential c k y).symm.trans hy)
  rw [hsnd, TrivSqZeroExt.inr_zero, add_zero] at hd
  apply (Gm.affinePointsEquiv ((algSpec (CommRingCat.of k)).obj (Opposite.op A)).hom).injective
  refine (adjointDeterminantCharacter_affinePoints H A g).trans ?_
  rw [map_one]
  apply Units.ext
  change (LinearEquiv.det (a.differential g)).val = (1 : DualNumber k)
  rw [← a.coordinateMatrix_det c A g, Matrix.GeneralLinearGroup.val_det_apply]
  exact hd

/-- In characteristic zero a smooth connected affine group with vanishing adjoint traces
has trivial adjoint determinant. The scheme kernel is smooth with full tangent space. -/
theorem adjointDeterminant_eq_zero_of_trace [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (ht : ∀ y : Additive (lieKernel H k), LinearMap.trace k (Additive (lieKernel H k))
      (LieAlgebra.ad k (Additive (lieKernel H k)) y) = 0) :
    adjointDeterminantCharacter H = 0 := by
  let χ := (adjointDeterminantCharacter H).toMul
  let j := kernelι χ
  have hc : IsClosedImmersion j.hom.hom.left := kernelι_isClosedImmersion _
  have hA : IsAffineHom (kernel χ).X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hft : LocallyOfFiniteType (kernel χ).X.hom := by
    rw [← j.hom.hom.w]
    infer_instance
  have hfull : SubgroupFunctor.range j = ⊤ := by
    apply RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j ⟨inferInstance,rfl⟩ hc
      (affineCartierSmooth k _ hA hft)
    rw [Submodule.eq_top_iff']
    intro y
    exact (mem_range_kernelι_iff χ y.toMul.val).mpr (comp_adjointDeterminant_eq_one y (ht y))
  have h1 := (mem_range_kernelι_iff χ (𝟙 H.X)).mp (by rw [show kernelι χ = j from rfl, hfull]; trivial)
  rw [Category.id_comp] at h1
  exact Additive.toMul.injective (Grp.hom_ext _ _ h1)

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- A smooth connected subgroup whose tangent image is the fixed algebra of a group
automorphism of a connected reductive group has trivial adjoint determinant. -/
theorem adjointDeterminant_eq_zero_of_fixed [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (hG : IsConnectedReductive G) (a : G ≅ G) (i : H ⟶ G) [Mono i.hom.hom]
    (hf : ∀ x : Additive (lieKernel G k), x ∈ LinearMap.range (targetMapLinear i k) ↔
      targetMapLinear a.hom k x = x) : adjointDeterminantCharacter H = 0 := by
  let e : Additive (lieKernel G k) ≃ₗ⁅k⁆ Additive (lieKernel G k) :=
    { targetMapLieHom a.hom k with
      invFun := targetMapLieHom a.inv k
      left_inv := fun x => by
        change ((targetMapLieHom a.inv k).comp (targetMapLieHom a.hom k)) x = x
        rw [← targetMapLieHom_comp, Iso.hom_inv_id, targetMapLieHom_id]; rfl
      right_inv := fun x => by
        change ((targetMapLieHom a.hom k).comp (targetMapLieHom a.inv k)) x = x
        rw [← targetMapLieHom_comp, Iso.inv_hom_id, targetMapLieHom_id]; rfl }
  have : LieAlgebra.HasCentralRadical k (Additive (lieKernel G k)) :=
    hasCentralRadical_of_isConnectedReductive G hG
  apply adjointDeterminant_eq_zero_of_trace
  intro w
  exact (Langlands.Algebra.FixedTrace.trace_fixed e (targetMapLieHom i k)
    (targetMapLinear_injective i k) hf w).trans
      (trace_toEnd_eq_zero_of_isConnectedReductive k hG _)

end Langlands.GroupScheme.Lie
