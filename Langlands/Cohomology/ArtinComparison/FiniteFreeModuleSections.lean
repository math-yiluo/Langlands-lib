import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.StdBasis

/-! # Sections of a finite free sheaf of modules -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace Langlands.Cohomology.ArtinComparison

private def coordinateCofan (S : Type u) [Ring S] (I : Type u) [Fintype I] :
    Cofan (fun _ : I ↦ ModuleCat.of S S) :=
  Cofan.mk (ModuleCat.of S (I → S)) fun i ↦
    ModuleCat.ofHom (LinearMap.id.smulRight (Pi.basisFun S I i))

private def coordinateCofanIsColimit (S : Type u) [Ring S] (I : Type u) [Fintype I] :
    IsColimit (coordinateCofan S I) := by
  refine Cofan.IsColimit.mk _ (fun s ↦
    ModuleCat.ofHom ((Pi.basisFun S I).constr ℕ (fun i ↦ s.inj i 1))) ?_ ?_
  · intro s i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (Pi.basisFun S I).constr ℕ (fun i ↦ s.inj i 1) ((1 : S) • Pi.basisFun S I i) =
      s.inj i 1
    rw [one_smul, Module.Basis.constr_basis]
  · intro s m hm
    apply ModuleCat.hom_ext
    apply (Pi.basisFun S I).ext
    intro i
    change m (Pi.basisFun S I i) =
      (Pi.basisFun S I).constr ℕ (fun j ↦ s.inj j 1) (Pi.basisFun S I i)
    rw [Module.Basis.constr_basis]
    have h := congrArg (fun f : ModuleCat.of S S ⟶ s.pt ↦ f 1) (hm i)
    change m ((1 : S) • Pi.basisFun S I i) = s.inj i 1 at h
    simpa only [one_smul] using h

section FreeSections

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  {S : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local instance evaluationAdditive (X : Cᵒᵖ) :
    (SheafOfModules.evaluation S X).Additive where
  map_add := rfl

private def coordinateToFreeIso (X : Cᵒᵖ) (I : Type u) [Fintype I] :
    ModuleCat.of (S.obj.obj X) (I → S.obj.obj X) ≅
      (SheafOfModules.free (R := S) I).val.obj X :=
  (coordinateCofanIsColimit (S.obj.obj X) I).coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit (SheafOfModules.evaluation S X)
      (fun _ : I ↦ SheafOfModules.unit S) SheafOfModules.ιFree
      (SheafOfModules.isColimitFreeCofan I))

private theorem coordinateToFreeIso_hom_apply (X : Cᵒᵖ) {I : Type u} [Fintype I] (i : I) :
    (coordinateToFreeIso (S := S) X I).hom (Pi.basisFun (S.obj.obj X) I i) =
      (SheafOfModules.ιFree (R := S) i).val.app X (1 : S.obj.obj X) := by
  let t := isColimitCofanMkObjOfIsColimit (SheafOfModules.evaluation S X)
    (fun _ : I ↦ SheafOfModules.unit S) SheafOfModules.ιFree
    (SheafOfModules.isColimitFreeCofan I)
  have h := (coordinateCofanIsColimit (S.obj.obj X) I).comp_coconePointUniqueUpToIso_hom t
    (Discrete.mk i)
  have h₁ := congrArg (fun f : ModuleCat.of (S.obj.obj X) (S.obj.obj X) ⟶
    (SheafOfModules.free (R := S) I).val.obj X ↦ f 1) h
  change (coordinateToFreeIso (S := S) X I).hom ((1 : S.obj.obj X) •
      Pi.basisFun (S.obj.obj X) I i) =
    (SheafOfModules.ιFree (R := S) i).val.app X (1 : S.obj.obj X) at h₁
  simpa only [one_smul] using h₁

/-- A finite free trivialization induces a basis of sections at each object of the site. -/
def freeSectionsBasis {M : SheafOfModules.{u} S} {I : Type u} [Fintype I]
    (b : SheafOfModules.free I ≅ M) (X : Cᵒᵖ) :
    Module.Basis I (S.obj.obj X) (M.val.obj X) :=
  (Pi.basisFun (S.obj.obj X) I).map
    (coordinateToFreeIso (S := S) X I ≪≫ (SheafOfModules.evaluation S X).mapIso b).toLinearEquiv

@[simp]
theorem freeSectionsBasis_apply {M : SheafOfModules.{u} S} {I : Type u} [Fintype I]
    (b : SheafOfModules.free I ≅ M) (X : Cᵒᵖ) (i : I) :
    freeSectionsBasis b X i =
      (SheafOfModules.ιFree i ≫ b.hom).val.app X (1 : S.obj.obj X) := by
  change b.hom.val.app X
    ((coordinateToFreeIso (S := S) X I).hom (Pi.basisFun (S.obj.obj X) I i)) =
    b.hom.val.app X ((SheafOfModules.ιFree i).val.app X (1 : S.obj.obj X))
  rw [coordinateToFreeIso_hom_apply]

end FreeSections

end Langlands.Cohomology.ArtinComparison
