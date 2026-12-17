import Langlands.Geometry.Perverse.WeilPointSections
import WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective
import WeilConjectures.SixFunctors.ProEtale.Adic.TwistedSection

/-! # Geometric sections and Frobenius-fixed images on the point -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 1100] CategoryTheory.instOverClass

section Homology

open _root_.DerivedCategory

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

private lemma homology_bijective_of_iso_single {A B : DerivedCategory D} (i : ℤ)
    (P : D) [Projective P] (u : A ≅ (singleFunctor D i).obj P) :
    Function.Bijective (fun f : A ⟶ B ↦ (homologyFunctor D i).map f) := by
  let H := homologyFunctor D i
  let v := H.mapIso u ≪≫ (singleFunctorCompHomologyFunctorIso D i).app P
  let e := (u.homCongr (Iso.refl B)).trans ((homSingleEquivOfProjective P i B).trans
    (v.symm.homCongr (Iso.refl (H.obj B))))
  have he : ∀ f, e f = H.map f := by
    intro f
    change v.hom ≫ homSingleToHomology P i B (u.inv ≫ f ≫ 𝟙 B) ≫ 𝟙 _ = _
    simp [v, H, homSingleToHomology]
  exact (funext he : ⇑e = _ ) ▸ e.bijective

private lemma sections_after_exact (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (P : C) [Projective (F.obj P)] (K : DerivedCategory C) (i : ℤ) :
    let S := (singleFunctor C i).obj P
    let U := F.mapDerivedCategory
    ∃ e : (U.obj S ⟶ U.obj K) ≃ (F.obj P ⟶ F.obj ((homologyFunctor C i).obj K)),
      e 0 = 0 ∧ ∀ f : S ⟶ K, e (U.map f) = F.map (homSingleToHomology P i K f) := by
  let S := (singleFunctor C i).obj P
  let U := F.mapDerivedCategory
  let H := homologyFunctor D i
  let α := F.mapDerivedCategoryHomologyFunctorIso i
  let β := (singleFunctorCompHomologyFunctorIso C i).app P
  let c := (F.mapDerivedCategorySingleFunctor i).app P
  let b : (U.obj S ⟶ U.obj K) ≃ (H.obj (U.obj S) ⟶ H.obj (U.obj K)) :=
    Equiv.ofBijective _ (homology_bijective_of_iso_single i (F.obj P) c)
  let e := b.trans (((α.app S).symm ≪≫ F.mapIso β).homCongr (α.app K).symm)
  have he (g : U.obj S ⟶ U.obj K) : e g =
      (F.map β.inv ≫ α.hom.app S) ≫ H.map g ≫ α.inv.app K := rfl
  refine ⟨e, by rw [he, Functor.map_zero, zero_comp, comp_zero], fun f ↦ ?_⟩
  rw [he, Category.assoc, ← Functor.comp_map U H, ← α.hom.naturality_assoc,
    Iso.hom_inv_id_app, Category.comp_id, Functor.comp_map, ← F.map_comp]
  rfl

end Homology

private lemma geometric_point_projective (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] :
    Projective (AdicSheaf.unit ℓ (Spec (.of k) ↘ Spec (.of k)).geometricFiber) where
  factors {E X} f g _ := by
    have : Epi g.hom := inferInstanceAs (Epi ((AdicSheaf.forget _).map g))
    have sur := (ModuleCat.epi_iff_surjective ((Sheaf.Γ _ _).map g.hom)).1 inferInstance
    obtain ⟨x, hx⟩ := sur (globalSectionOfModHom f)
    obtain ⟨h, rfl⟩ := (bijective_globalSectionOfModHom E).2 x
    exact ⟨h, (bijective_globalSectionOfModHom X).1 ((globalSectionOfModHom_comp h g).trans hx)⟩

set_option maxHeartbeats 600000 in
theorem weilPointSections : WeilPointSectionsStatement.{u} := by
  intro k _ _ ℓ _ _ K i
  let A := WeilSheaf.adicConstant k ℓ (Spec (.of k))
  let F : ProEtaleWeilSheaf k ℓ (Spec (.of k)) ⥤
      AdicSheaf ℓ (Spec (.of k) ↘ Spec (.of k)).geometricFiber :=
    Endofunctor.IsoAlgebra.forget _
  have : Projective (F.obj A.obj) := geometric_point_projective k ℓ
  let : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ (Spec (.of k))) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  let : HasDerivedCategory.{u + 1} (AdicSheaf ℓ (Spec (.of k) ↘ Spec (.of k)).geometricFiber) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  obtain ⟨e, h0, he⟩ := sections_after_exact F A.obj K.obj i
  let G := (WeilComplex.homologySheaf i).obj K
  let b := Equiv.ofBijective _ (bijective_globalSectionOfModHom G.obj.carrier)
  refine ⟨e.trans b, ?_, fun f ↦ ?_⟩
  · exact (congrArg b h0).trans globalSectionOfModHom_zero
  · let g := (WeilComplex.homologySheafSingleComplexIso i A).inv ≫
      (WeilComplex.homologySheaf i).map f
    let x := oneGlobalSection (l := ℓ) (Spec (.of k) ↘ Spec (.of k)).geometricFiber
    have hx : A.globalSections.frobenius x = x :=
      WeilSheaf.adicConstant_globalSections_str_one (k₀ := k) (l := ℓ) (X := Spec (.of k))
    have h : (e.trans b) (F.mapDerivedCategory.map f.hom) =
        WeilSheaf.globalSectionsLinearMap g x := by
      exact (congrArg b (he f.hom)).trans (globalSectionOfModHom_eq (F.map g.hom))
    refine ⟨h, ?_⟩
    have hg := WeilSheaf.globalSectionsLinearMap_frobenius g x
    rw [hx] at hg
    exact (congrArg G.globalSections.frobenius h).trans (hg.symm.trans h.symm)

end Langlands.Geometry.Perverse
