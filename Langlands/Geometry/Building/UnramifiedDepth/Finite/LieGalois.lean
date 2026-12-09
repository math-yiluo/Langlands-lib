import Langlands.Geometry.Building.UnramifiedDepth.Finite.UpperLie
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Naturality of coefficient conjugation on the upper Lie algebra -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

section Tower

variable (k l K : Type u) [Field k] [Field l] [Field K]
  [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

local notation "Gₗ" => baseChanged k l G
local notation "Gꜰ" => baseChanged k K G
local notation "Gₗꜰ" => baseChanged l K (baseChanged k l G)

private theorem kernelBaseChange_tower_targetMap_of_fst
    (f : Gₗꜰ ⟶ Gꜰ)
    (hf : f.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (Gₗ).X.hom (baseMap l K) ≫ pullback.fst G.X.hom (baseMap k l))
    (Z : Additive (lieKernel Gₗꜰ K)) :
    Lie.kernelBaseChangeLinearEquiv k K G K
      (Lie.targetMapLinear f K Z) =
    Lie.kernelBaseChangeLinearEquiv k l G K (Lie.kernelBaseChangeLinearEquiv l K Gₗ K Z) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (Lie.affineBaseChangeEquiv k K G (DualNumber K)
      (Z.toMul.val ≫ f.hom.hom)).left =
    (Lie.affineBaseChangeEquiv k l G (DualNumber K)
      (Lie.affineBaseChangeEquiv l K Gₗ (DualNumber K) Z.toMul.val)).left
  simp only [Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc]
  exact congrArg (Z.toMul.val.left ≫ ·) hf

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R l] [Algebra A K]

omit [CommRing R] [Algebra R l] in
private theorem relativeLieExtend_projection (X : GenericLie R Gₗ) :
    Lie.kernelBaseChangeLinearEquiv k K G K
      (GenericLie.equiv A Gꜰ (relativeLieExtend k l K G R A X)) =
    lieKernelMapLinear G ((Algebra.ofId l K).restrictScalars k)
      (Lie.kernelBaseChangeLinearEquiv k l G l (GenericLie.equiv R Gₗ X)) := by
  rw [relativeLieExtend_apply, GenericLie.map_apply, LinearEquiv.apply_symm_apply,
    kernelBaseChange_tower_targetMap_of_fst k l K G _ (towerBaseChangeIso_hom_fst k l K G),
    GenericLie.baseChangeMap_apply, LinearEquiv.apply_symm_apply]
  change Lie.kernelBaseChangeLinearEquiv k l G K
    (Lie.kernelBaseChangeLinearEquiv l K Gₗ K
      ((Lie.kernelBaseChangeLinearEquiv l K Gₗ K).symm
        (lieKernelMapLinear Gₗ (Algebra.ofId l K) (GenericLie.equiv R Gₗ X)))) = _
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_naturality]

end Tower

section CoefficientAction

variable {k K R : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra R K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

/-- The additive coefficient action on the generic Lie algebra of a scalar-extended group. -/
def genericLieCoefficientAction (σ : K ≃ₐ[k] K) :
    GenericLie R (baseChanged k K G) →+ GenericLie R (baseChanged k K G) :=
  let e := (GenericLie.equiv R (baseChanged k K G)).toAddEquiv
  e.symm.toAddMonoidHom.comp
    ((Lie.baseChangeGaloisEquiv k K G σ).toAddEquiv.toAddMonoidHom.comp e.toAddMonoidHom)

omit [CommRing R] [Algebra R K] in
theorem genericLieCoefficientAction_apply (σ : K ≃ₐ[k] K)
    (X : GenericLie R (baseChanged k K G)) :
    genericLieCoefficientAction G σ X =
      (GenericLie.equiv R (baseChanged k K G)).symm
        (Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv R (baseChanged k K G) X)) :=
  rfl

omit [CommRing R] [Algebra R K] in
private theorem genericLieCoefficientAction_projection (σ : K ≃ₐ[k] K)
    (X : GenericLie R (baseChanged k K G)) :
    Lie.kernelBaseChangeLinearEquiv k K G K
      (GenericLie.equiv R (baseChanged k K G) (genericLieCoefficientAction G σ X)) =
    lieKernelMapLinear G σ.toAlgHom
      (Lie.kernelBaseChangeLinearEquiv k K G K (GenericLie.equiv R (baseChanged k K G) X)) := by
  rw [genericLieCoefficientAction_apply, LinearEquiv.apply_symm_apply,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]

end CoefficientAction

section Relative

variable (k l K : Type u) [Field k] [Field l] [Field K]
  [Algebra k l] [Algebra l K] [Algebra k K] [IsScalarTower k l K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
  (R A : Type u) [CommRing R] [CommRing A] [Algebra R l] [Algebra A K]

omit [CommRing R] [Algebra R l] in
/-- Relative Lie extension intertwines coefficient automorphisms that commute
with the field map. -/
theorem relativeLieExtend_coefficientAction
    (σ : l ≃ₐ[k] l) (τ : K ≃ₐ[k] K)
    (h : ∀ a : l, algebraMap l K (σ a) = τ (algebraMap l K a))
    (X : GenericLie R (baseChanged k l G)) :
    relativeLieExtend k l K G R A (genericLieCoefficientAction G σ X) =
      genericLieCoefficientAction G τ (relativeLieExtend k l K G R A X) := by
  apply (GenericLie.equiv A (baseChanged k K G)).injective
  apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
  rw [relativeLieExtend_projection, genericLieCoefficientAction_projection,
    genericLieCoefficientAction_projection, relativeLieExtend_projection]
  let c : l →ₐ[k] K := (Algebra.ofId l K).restrictScalars k
  have hcomp : c.comp σ.toAlgHom = τ.toAlgHom.comp c := AlgHom.ext h
  rw [← Lie.kernelCoefficientMap_comp, ← Lie.kernelCoefficientMap_comp, hcomp]

private theorem map_tower_coefficientAction_of_fst
    (f : baseChanged l K (baseChanged k l G) ⟶ baseChanged k K G)
    (hf : f.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (baseChanged k l G).X.hom (baseMap l K) ≫
        pullback.fst G.X.hom (baseMap k l))
    (τ : K ≃ₐ[l] K)
    (X : GenericLie A (baseChanged l K (baseChanged k l G))) :
    GenericLie.map A f (genericLieCoefficientAction (baseChanged k l G) τ X) =
      genericLieCoefficientAction G (τ.restrictScalars k) (GenericLie.map A f X) := by
  apply (GenericLie.equiv A (baseChanged k K G)).injective
  apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
  simp only [GenericLie.map_apply, LinearEquiv.apply_symm_apply,
    kernelBaseChange_tower_targetMap_of_fst k l K G f hf, genericLieCoefficientAction_projection]
  rw [Lie.kernelBaseChangeLinearEquiv_naturality]
  rfl

/-- The upper differential of the tower identification intertwines the
coefficient action over the intermediate field with its restriction. -/
theorem map_towerBaseChangeIso_coefficientAction (τ : K ≃ₐ[l] K) :
    Function.Semiconj (GenericLie.map A (towerBaseChangeIso k l K G).hom)
      (genericLieCoefficientAction (baseChanged k l G) τ)
      (genericLieCoefficientAction G (τ.restrictScalars k)) :=
  map_tower_coefficientAction_of_fst k l K G A _ (towerBaseChangeIso_hom_fst k l K G) τ

end Relative

section Upper

variable (l L K : Type u) [Field l] [Field L] [Field K]
  [Algebra l L] [Algebra L K] [Algebra l K] [IsScalarTower l L K]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  (f : baseChanged l K G ⟶ H)
  (R A : Type u) [CommRing R] [CommRing A] [Algebra R L] [Algebra A K]

omit [CommRing R] [Algebra R L] in
/-- The two relative coefficient actions are intertwined by upper Lie extension
if the coefficient maps commute and the final differential is equivariant. -/
theorem upperLieMap_coefficientAction
    (σ : L ≃ₐ[l] L) (τ : K ≃ₐ[l] K) (a : GenericLie A H →+ GenericLie A H)
    (h : ∀ x : L, algebraMap L K (σ x) = τ (algebraMap L K x))
    (ha : ∀ Y : GenericLie A (baseChanged l K G),
      GenericLie.map A f (genericLieCoefficientAction G τ Y) =
        a (GenericLie.map A f Y))
    (X : GenericLie R (baseChanged l L G)) :
    upperLieMap l L K f R A (genericLieCoefficientAction G σ X) =
      a (upperLieMap l L K f R A X) := by
  rw [upperLieMap_apply, relativeLieExtend_coefficientAction l L K G R A σ τ h, ha,
    ← upperLieMap_apply]

end Upper

end Langlands.Geometry.Building
