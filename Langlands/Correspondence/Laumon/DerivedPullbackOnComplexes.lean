import Langlands.Correspondence.Laumon.ChartSpecializationCone
import Langlands.CategoryTheory.DerivedExactOnComplexes

/-!
# Derived pro-étale pullbacks on complexes
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The derived pullback on the image of a complex: `Lf^* (Q K) ≅ Q (f^* K)`. -/
def leftDerivedUpperStarObjQIso
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) ℤ) :=
  objQIso ((f)^*⟦Λ⟧) L((f)^*⟦Λ⟧) (asIso ((f)^*⟦Λ⟧).leftDerivedFunctorCounit) K

theorem leftDerivedUpperStarObjQIso_hom
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y)) ℤ) :
    (leftDerivedUpperStarObjQIso Λ f K).hom =
      (leftDerivedUpperStarIsoMapDerivedCategory Λ f).hom.app (DerivedCategory.Q.obj K) ≫
        ((f)^*⟦Λ⟧).mapDerivedCategoryFactors.hom.app K :=
  objQIso_hom_eq ((f)^*⟦Λ⟧) (leftDerivedUpperStarIsoMapDerivedCategory Λ f)
    (asIso ((f)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (((f)^*⟦Λ⟧).leftDerivedFunctorIsoMapDerivedCategory_hom_fac) K

private lemma real_aux {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₂' X₃ X₄ X₆ Y₁ Y₂ Z W : 𝒞}
    {c : X₀ ⟶ X₆} {a₁ : X₀ ⟶ X₁} {a₂ : X₁ ⟶ X₂} {k : X₂ ⟶ X₂'} {k' : X₂' ⟶ X₂} {a₃ : X₂ ⟶ X₃}
    {a₄ : X₃ ⟶ X₄} {a₅ : X₄ ⟶ X₆} {m : X₆ ⟶ Y₁} {b₁ : Y₁ ⟶ Y₂} {b₁' : X₆ ⟶ X₄} {m' : X₄ ⟶ Y₂}
    {p : X₃ ⟶ Y₂} {q : Y₂ ⟶ Z} {l₂ : Y₁ ⟶ Z} {r : X₂ ⟶ Z} {s : X₁ ⟶ W} {t : W ⟶ Z}
    {l₃ : X₀ ⟶ W}
    (hc : c = a₁ ≫ a₂ ≫ k ≫ k' ≫ a₃ ≫ a₄ ≫ a₅) (hk : k ≫ k' = 𝟙 _)
    (hnF : m ≫ b₁ = b₁' ≫ m') (h55 : a₅ ≫ b₁' = 𝟙 _) (h4m : a₄ ≫ m' = p) (h2 : l₂ = b₁ ≫ q)
    (hn2 : a₃ ≫ p ≫ q = r) (hn1 : a₂ ≫ r = s ≫ t) (h3 : l₃ = a₁ ≫ s) :
    c ≫ m ≫ l₂ = l₃ ≫ t := by
  subst hc h2 h3 h4m hn2
  simp only [Category.assoc] at hn1 ⊢
  rw [reassoc_of% hk, reassoc_of% hnF, reassoc_of% h55, hn1]

/-- The derived composition isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` on the image of a complex is
the image of the composition isomorphism `(f ≫ g)^* ≅ g^* ⋙ f^*` of module objects. -/
theorem leftDerivedUpperStarComp_hom_app_Q
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z)) ℤ) :
    (leftDerivedUpperStarComp Λ f g).hom.app (DerivedCategory.Q.obj K) ≫
        L((f)^*⟦Λ⟧).map (leftDerivedUpperStarObjQIso Λ g K).hom ≫
        (leftDerivedUpperStarObjQIso Λ f
          ((((g)^*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
      (leftDerivedUpperStarObjQIso Λ (f ≫ g) K).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarComp Λ f g).hom
          (ComplexShape.up ℤ)).app K) := by
  have hc : (leftDerivedUpperStarComp Λ f g).hom.app (DerivedCategory.Q.obj K) =
      ((leftDerivedUpperStarIsoMapDerivedCategory Λ (f ≫ g)).hom.app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryNatIso (upperStarComp Λ f g)).hom.app
          (DerivedCategory.Q.obj K) ≫
        ((g)^*⟦Λ⟧ ⋙ (f)^*⟦Λ⟧).leftDerivedFunctorIsoMapDerivedCategory.inv.app
          (DerivedCategory.Q.obj K)) ≫
        ((g)^*⟦Λ⟧ ⋙ (f)^*⟦Λ⟧).leftDerivedFunctorIsoMapDerivedCategory.hom.app
          (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryCompIso ((g)^*⟦Λ⟧) ((f)^*⟦Λ⟧)).inv.app
          (DerivedCategory.Q.obj K) ≫
        ((f)^*⟦Λ⟧).mapDerivedCategory.map
          ((leftDerivedUpperStarIsoMapDerivedCategory Λ g).inv.app (DerivedCategory.Q.obj K)) ≫
        (leftDerivedUpperStarIsoMapDerivedCategory Λ f).inv.app
          (L((g)^*⟦Λ⟧).obj (DerivedCategory.Q.obj K)) :=
    rfl
  have hg : (leftDerivedUpperStarIsoMapDerivedCategory Λ g).inv.app (DerivedCategory.Q.obj K) ≫
      (leftDerivedUpperStarObjQIso Λ g K).hom = ((g)^*⟦Λ⟧).mapDerivedCategoryFactors.hom.app K := by
    rw [leftDerivedUpperStarObjQIso_hom, Iso.inv_hom_id_app_assoc]
  have hci : DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
      (Iso.refl ((g)^*⟦Λ⟧ ⋙ (f)^*⟦Λ⟧)) (ComplexShape.up ℤ)).hom.app K) = 𝟙 _ :=
    (congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)).trans
      (DerivedCategory.Q.map_id _)
  have hn2 := Functor.mapDerivedCategoryCompIso_fac ((g)^*⟦Λ⟧) ((f)^*⟦Λ⟧) K
  rw [hci] at hn2
  have hn2' : (Functor.mapDerivedCategoryCompIso ((g)^*⟦Λ⟧) ((f)^*⟦Λ⟧)).inv.app
        (DerivedCategory.Q.obj K) ≫
      ((f)^*⟦Λ⟧).mapDerivedCategory.map (((g)^*⟦Λ⟧).mapDerivedCategoryFactors.hom.app K) ≫
        ((f)^*⟦Λ⟧).mapDerivedCategoryFactors.hom.app
          ((((g)^*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      ((g)^*⟦Λ⟧ ⋙ (f)^*⟦Λ⟧).mapDerivedCategoryFactors.hom.app K :=
    (congrArg (fun x => _ ≫ _ ≫ x) (Category.comp_id _).symm).trans hn2
  exact real_aux
    (hc.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    (Iso.inv_hom_id_app _ _)
    ((leftDerivedUpperStarIsoMapDerivedCategory Λ f).hom.naturality
      (leftDerivedUpperStarObjQIso Λ g K).hom)
    (Iso.inv_hom_id_app _ _)
    ((((f)^*⟦Λ⟧).mapDerivedCategory.map_comp _ _).symm.trans
      (congrArg ((f)^*⟦Λ⟧).mapDerivedCategory.map hg))
    (leftDerivedUpperStarObjQIso_hom Λ f _) hn2'
    (Functor.mapDerivedCategoryNatIso_fac (upperStarComp Λ f g) K)
    (leftDerivedUpperStarObjQIso_hom Λ (f ≫ g) K)

/-- The transport along an equality `m = m'` of the derived pullback of the image of a complex. -/
theorem leftDerivedUpperStar_eqToHom_app_Q {S T : Scheme.{u}} {m m' : S ⟶ T} (e : m = m')
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T)) ℤ)
    (h : L((m)^*⟦Λ⟧).obj (DerivedCategory.Q.obj K) = L((m')^*⟦Λ⟧).obj (DerivedCategory.Q.obj K)) :
    eqToHom h ≫ (leftDerivedUpperStarObjQIso Λ m' K).hom =
      (leftDerivedUpperStarObjQIso Λ m K).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarCongr Λ e).hom
          (ComplexShape.up ℤ)).app K) := by
  subst e
  simp [upperStarCongr_self]

private lemma square_assemble {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ Y₁ Y₂ Z₀ Z₁ W : 𝒞}
    {cH : X₀ ⟶ X₁} {cHi : X₁ ⟶ X₀} {A₁ : X₁ ⟶ W} {A₂ : W ⟶ Z₀} {E : X₀ ⟶ X₂}
    {cH' : X₂ ⟶ X₃} {Bp : X₃ ⟶ Z₁} {L₁ : X₀ ⟶ Y₁} {L₂ : X₂ ⟶ Y₂} {u₁ : Y₁ ⟶ Z₀}
    {u₁' : Z₀ ⟶ Y₁} {e₀ : Y₁ ⟶ Y₂} {u₂ : Y₂ ⟶ Z₁} (hinv : cHi ≫ cH = 𝟙 _)
    (hc₁ : cH ≫ A₁ ≫ A₂ = L₁ ≫ u₁) (hu : u₁ ≫ u₁' = 𝟙 _) (hc₂ : cH' ≫ Bp = L₂ ≫ u₂)
    (he : E ≫ L₂ = L₁ ≫ e₀) :
    (cHi ≫ E ≫ cH') ≫ Bp = A₁ ≫ A₂ ≫ u₁' ≫ e₀ ≫ u₂ := by
  have h₁ : cHi ≫ L₁ = A₁ ≫ A₂ ≫ u₁' := by
    rw [← Category.comp_id L₁, ← hu, ← reassoc_of% hc₁, reassoc_of% hinv]
  rw [Category.assoc, Category.assoc, hc₂, reassoc_of% he, reassoc_of% h₁]

/-- **The pullback comparison of a commutative square on complexes**: on the image of a complex,
`pullbackSquareComparison` is computed by the comparison `upperStarSquareComparison` of pullbacks
of module objects. -/
theorem pullbackSquareComparison_hom_app_Q {X₁ Y₁ X₂ Y₂ : Scheme.{u}} {p : X₁ ⟶ Y₁}
    {q : Y₂ ⟶ Y₁} {p' : X₂ ⟶ Y₂} {q' : X₂ ⟶ X₁} (sq : CommSq q' p' p q)
    (K : CochainComplex (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y₁) Ab.{u + 1})
      (condensedRingObj Λ Y₁)) ℤ) :
    (pullbackSquareComparison Λ sq).hom.app (DerivedCategory.Q.obj K) ≫
        L((q')^*⟦Λ⟧).map (leftDerivedUpperStarObjQIso Λ p K).hom ≫
        (leftDerivedUpperStarObjQIso Λ q'
          ((((p)^*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
      L((p')^*⟦Λ⟧).map (leftDerivedUpperStarObjQIso Λ q K).hom ≫
        (leftDerivedUpperStarObjQIso Λ p'
          ((((q)^*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (upperStarSquareComparison Λ sq).hom (ComplexShape.up ℤ)).app K) := by
  have hu : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarComp Λ p' q).hom
        (ComplexShape.up ℤ)).app K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarComp Λ p' q).inv
        (ComplexShape.up ℤ)).app K) = 𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      (HomologicalComplex.hom_ext _ _ fun n => (upperStarComp Λ p' q).hom_inv_id_app (K.X n))).trans
        (DerivedCategory.Q.map_id _))
  have hm : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      (upperStarSquareComparison Λ sq).hom (ComplexShape.up ℤ)).app K) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarComp Λ p' q).inv
        (ComplexShape.up ℤ)).app K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarCongr Λ sq.w.symm).hom
        (ComplexShape.up ℤ)).app K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (upperStarComp Λ q' p).hom
        (ComplexShape.up ℤ)).app K) := by
    have e : (upperStarSquareComparison Λ sq).hom = (upperStarComp Λ p' q).inv ≫
        (upperStarCongr Λ sq.w.symm).hom ≫ (upperStarComp Λ q' p).hom := by
      rw [upperStarSquareComparison_eq]
      rfl
    rw [e, NatTrans.mapHomologicalComplex_comp, NatTrans.mapHomologicalComplex_comp,
      NatTrans.comp_app, NatTrans.comp_app, DerivedCategory.Q.map_comp,
      DerivedCategory.Q.map_comp]
  rw [hm, pullbackSquareComparison_hom_app Λ sq]
  exact square_assemble (Iso.inv_hom_id_app (leftDerivedUpperStarComp Λ p' q) _)
    (leftDerivedUpperStarComp_hom_app_Q Λ p' q K) hu (leftDerivedUpperStarComp_hom_app_Q Λ q' p K)
    (leftDerivedUpperStar_eqToHom_app_Q Λ sq.w.symm K _)

end Langlands.Henniart.Laumon
