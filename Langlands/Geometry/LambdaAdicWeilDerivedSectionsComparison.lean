import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.CommIsoComp
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PullbackComparisonOfAcyclic

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Abelian
open DerivedCategory

set_option autoImplicit false

local notation "c" => ComplexShape.up ℤ
local notation "q" => Functor.obj (HomotopyCategory.quotient _ c)
local notation "qm" => CategoryTheory.Functor.map (HomotopyCategory.quotient _ c)
local notation "D" => Functor.mapDerivedCategory
local notation "R" => Functor.rightDerivedFunctor
local notation "uR" => Functor.rightDerivedFunctorUnit
local notation:max "C[" F "]" => Functor.mapHomologicalComplex F c

section Comparison

variable {A B V : Type*} [Category A] [Category B] [Category V]
  [Abelian A] [Abelian B] [Abelian V] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory V] [HasKInjectiveResolutions A]
  {F : A ⥤ B} {H : B ⥤ V} {G : A ⥤ V} [F.Additive] [H.Additive] [G.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- For an exact functor of sections on the base, derive a direct-image identification. -/
def rightDerivedSectionsOverExact (γ : F ⋙ H ≅ G) :
    R G ≅ R F ⋙ D H :=
  rightDerivedFunctorNatIso γ.symm ≪≫ rightDerivedFunctorCompMapDerivedCategoryIso F H

private theorem rightDerivedSectionsOverExact_hom_fac (γ : F ⋙ H ≅ G)
    (K : CochainComplex A ℤ) :
    (uR G).app (q K) ≫ (rightDerivedSectionsOverExact γ).hom.app (Qh.obj (q K)) =
      Qh.map (qm ((NatTrans.mapHomologicalComplex γ.inv c).app K)) ≫
        H.mapDerivedCategoryFactorsh.inv.app (q (C[F].obj K)) ≫
        (D H).map ((uR F).app (q K)) := by
  have h := rightDerivedFunctorCompMapDerivedCategoryIso_hom_fac F H (q K)
  rw [rightDerivedFunctorCompMapDerivedCategoryUnit_app_eq,
    mapHomotopyCategoryCompIso_refl_inv_app, Qh.map_id, Category.id_comp] at h
  simp only [rightDerivedSectionsOverExact, Iso.trans_hom, NatTrans.comp_app,
    rightDerivedFunctorNatIso, rightDerivedFunctorNatTrans, rightDerivedNatTrans_app_assoc,
    Functor.whiskerRight_app]
  rw [h]
  rfl

private theorem rightDerivedSectionsOverExact_inv_fac (γ : F ⋙ H ≅ G)
    (K : CochainComplex A ℤ) :
    H.mapDerivedCategoryFactorsh.inv.app (q (C[F].obj K)) ≫
        (D H).map ((uR F).app (q K)) ≫
        (rightDerivedSectionsOverExact γ).inv.app (Qh.obj (q K)) =
      Qh.map (qm ((NatTrans.mapHomologicalComplex γ.hom c).app K)) ≫
        (uR G).app (q K) := by
  have h := rightDerivedFunctorCompMapDerivedCategoryIso_hom_fac F H (q K)
  rw [rightDerivedFunctorCompMapDerivedCategoryUnit_app_eq,
    mapHomotopyCategoryCompIso_refl_inv_app, Qh.map_id, Category.id_comp] at h
  change _ = H.mapDerivedCategoryFactorsh.inv.app (q (C[F].obj K)) ≫
    (D H).map ((uR F).app (q K)) at h
  simp only [rightDerivedSectionsOverExact, Iso.trans_inv, NatTrans.comp_app,
    rightDerivedFunctorNatIso, Iso.symm_inv]
  rw [← reassoc_of% h, Iso.hom_inv_id_app_assoc]
  simp only [rightDerivedFunctorNatTrans, rightDerivedNatTrans_app, Functor.whiskerRight_app]
  rfl

end Comparison

section Pullback

variable {A B S V : Type*} [Category A] [Category B] [Category S] [Category V]
  [Abelian A] [Abelian B] [Abelian S] [Abelian V]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory S] [HasDerivedCategory V]
  [HasKInjectiveResolutions A] [HasKInjectiveResolutions B]
  {F : A ⥤ S} {F' : B ⥤ S} {H : S ⥤ V} {G : A ⥤ V} {G' : B ⥤ V}
  [F.Additive] [F'.Additive] [H.Additive] [G.Additive] [G'.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {P L : A ⥤ B} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.PreservesKInjectiveComplexes]

/-- An underived sections comparison determines the effect of pullback on derived sections. -/
theorem rightDerivedSectionsOverExact_pullback
    (α : F ⟶ P ⋙ F') (β : P ≅ L) (γ : F ⋙ H ≅ G) (γ' : F' ⋙ H ≅ G')
    (δ : L ⋙ G' ≅ G)
    (h : ∀ M, γ.inv.app M ≫ H.map (α.app M) ≫ γ'.hom.app (P.obj M) ≫
      G'.map (β.hom.app M) = δ.inv.app M) (X : DerivedCategory A) :
    (rightDerivedSectionsOverExact γ).hom.app X ≫
      (D H).map ((rightDerivedPullback P α).app X) ≫
      (rightDerivedSectionsOverExact γ').inv.app ((D P).obj X) ≫
      (R G').map ((mapDerivedCategoryNatIso β).hom.app X) =
        (rightDerivedFunctorIsoMapDerivedCategoryComp δ).hom.app X := by
  suffices hh : (rightDerivedSectionsOverExact γ).hom ≫
      whiskerRight (rightDerivedPullback P α) (D H) ≫
      (Functor.associator _ _ _).hom ≫
      whiskerLeft (D P) (rightDerivedSectionsOverExact γ').inv ≫
      whiskerRight (mapDerivedCategoryNatIso β).hom (R G') =
      (rightDerivedFunctorIsoMapDerivedCategoryComp δ).hom by
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp] using NatTrans.congr_app hh X
  refine (R G).rightDerived_ext (uR G) (HomotopyCategory.quasiIso A c) _ _ _ ?_
  ext Y
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp]
  rw [reassoc_of% rightDerivedSectionsOverExact_hom_fac γ K,
    rightDerivedFunctorIsoMapDerivedCategoryComp_hom_fac δ,
    mapDerivedCategoryCompRightDerivedFunctorUnit_app, mapHomotopyCategoryCompIso_refl_inv_app,
    Qh.map_id, Category.id_comp]
  rw [← (D H).map_comp_assoc, rightDerivedPullback_fac_app]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  let a := (NatTrans.mapHomologicalComplex α c).app K
  let K' := C[P].obj K
  let b := (NatTrans.mapHomologicalComplex β.hom c).app K
  have ha := (H.mapDerivedCategoryFactorsh.inv.naturality (qm a)).symm
  change H.mapDerivedCategoryFactorsh.inv.app (q (C[F].obj K)) ≫
      (D H).map (Qh.map (qm a)) =
    Qh.map (qm (C[H].map a)) ≫ H.mapDerivedCategoryFactorsh.inv.app (q (C[F'].obj K')) at ha
  rw [reassoc_of% ha]
  have hn := (rightDerivedSectionsOverExact γ').inv.naturality
    (P.mapDerivedCategoryFactorsh.inv.app (q K))
  change (D H).map ((R F').map (P.mapDerivedCategoryFactorsh.inv.app (q K))) ≫
      (rightDerivedSectionsOverExact γ').inv.app ((D P).obj (Qh.obj (q K))) = _ at hn
  rw [reassoc_of% hn]
  erw [reassoc_of% rightDerivedSectionsOverExact_inv_fac γ' K']
  rw [← (R G').map_comp, mapDerivedCategoryFactorsh_inv_app_mapDerivedCategoryNatIso_hom_app,
    (R G').map_comp]
  have hb := (uR G').naturality (qm b)
  change Qh.map (qm (C[G'].map b)) ≫ (uR G').app (q (C[L].obj K)) =
    (uR G').app (q K') ≫ (R G').map (Qh.map (qm b)) at hb
  erw [← reassoc_of% hb]
  simp only [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  have hK :
      (NatTrans.mapHomologicalComplex γ.inv c).app K ≫ C[H].map a ≫
        (NatTrans.mapHomologicalComplex γ'.hom c).app K' ≫ C[G'].map b =
      (NatTrans.mapHomologicalComplex δ.inv c).app K := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact h (K.X n)
  rw [hK]
  rfl

end Pullback

end Langlands.Geometry.LambdaAdicWeilSheaf
