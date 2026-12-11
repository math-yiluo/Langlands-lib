import Langlands.Geometry.LambdaAdicWeilSheafInputs

/-! # The Weil cocycle of the derived carrier of a Weil sheaf

For a Weil sheaf `F` on `X₀` with constructible condensed carrier, the Library's
`derivedFrobeniusIso F hF j Fj hFr` identifies the derived pullback of the carrier along a lift
`Fj = F ≫ Frʲ` of the `j`-th Frobenius power with the carrier. This file proves that these
identifications form a cocycle: for lifts `Φ` of the Frobenius and `Fj` of its `j`-th power,
`derivedFrobeniusIso_comp_hom` writes the identification for `Φ ≫ Fj` as the pasting of those for
`Φ` and `Fj` along `boundedConstructibleUpperStarComp`.

The ingredients are
* the comparison of derived pullback in degree zero with composition (`singlePullbackIso_comp`);
* the Frobenius trivializations `frobeniusTrivialization` of pullbacks of module objects along
  composites with absolute Frobenius powers, and their additivity and naturality;
* the pseudofunctoriality of `CondensedRing.upperStarIsoLowerStarInv`
  (`upperStarIsoLowerStarInv_hom_app_trans`), proved through the units of the adjunctions
  `(e⁻¹)_* ⊣ e_*`;
* the coherence of the pushforwards of `ℓ`-adic sheaves and of their comparison
  `adicLowerStarCompCondensedModIso` with module objects;
* the recursion `φ_{j+1} = φ₁ ∘ (Fr¹)^* φ_j` of the iterated Weil structure
  (`frobeniusPowIso_succ_hom_eq`, `condensedFrobeniusPowIso_succ`).
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] CategoryTheory.Sheaf.monoidalCategory

noncomputable local instance (priority := 30000) adicDerivedCocycle {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Generic

open MonoidalCategory

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCountableCoproducts C]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasCountableCoproducts D]
  [HasColimitsOfShape ℤ D] [HasExactColimitsOfShape ℤ D]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).obj X)]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D]

/-- On an object placed in degree zero, the isomorphism `L(A) ≅ L(B) ⋙ L(B')` induced by
`e : A ≅ B ⋙ B'` of exact functors is `e` placed in degree zero. -/
theorem leftDerivedFunctorFactorIso_hom_app_singleFunctor_obj {A : C ⥤ E} {B : C ⥤ D}
    {B' : D ⥤ E} [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
    [B'.Additive] [PreservesFiniteLimits B'] [PreservesFiniteColimits B'] (e : A ≅ B ⋙ B')
    (X : C) :
    (Functor.leftDerivedFunctorFactorIso e).hom.app ((DerivedCategory.singleFunctor C 0).obj X) ≫
        B'.leftDerivedFunctor.map (B.singleFunctorCompLeftDerivedFunctorIso.hom.app X) ≫
        B'.singleFunctorCompLeftDerivedFunctorIso.hom.app (B.obj X) =
      A.singleFunctorCompLeftDerivedFunctorIso.hom.app X ≫
        (DerivedCategory.singleFunctor E 0).map (e.hom.app X) := by
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    Functor.leftDerivedFunctorCompIso_hom_app_singleFunctor_obj,
    Functor.leftDerivedFunctorNatIso_hom_app_singleFunctor_obj]

end Generic

section Single

variable {k : Type u} [Field k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

theorem singlePullbackIso_hom_hom
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (f : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base) :
    (singlePullbackIso M hM f).hom.hom =
      ((upperStar (Profinite.padicAlgClRingObj ℓ) f.left).singleFunctorCompLeftDerivedFunctorIso).hom.app M := by
  simp [singlePullbackIso, boundedConstructibleUpperStarSingleFunctorIso,
    Functor.singleFunctorCompLeftDerivedFunctorIso, boundedConstructibleUpperStarCompatibility,
    CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory]

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
theorem singleIso_hom_hom
    {M N : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N)
    (φ : M ≅ N) :
    (singleIso hM hN φ).hom.hom = (DerivedCategory.singleFunctor _ 0).map φ.hom := by
  simp [singleIso]

theorem ordinaryPullback_map_hom (f : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    {A B : Realized ℓ (geometricFibre k X₀).base.left} (φ : A ⟶ B) :
    ((ordinaryPullback ℓ f).map φ).hom =
      (upperStar (Profinite.padicAlgClRingObj ℓ) f.left).leftDerivedFunctor.map φ.hom :=
  rfl

/-- The derived pullback of a module in degree zero along a composite, computed in degree
zero, is compatible with the composition isomorphisms. -/
theorem singlePullbackIso_comp
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (f g : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base) :
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).hom.app
        ⟨(DerivedCategory.singleFunctor _ 0).obj M,
          boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ ≫
      (ordinaryPullback ℓ f).map (singlePullbackIso M hM g).hom ≫
      (singlePullbackIso _ (IsConstructibleModuleObject.upperStar _ g.left hM) f).hom =
    (singlePullbackIso M hM (f ≫ g)).hom ≫
      (singleIso (IsConstructibleModuleObject.upperStar _ (f ≫ g).left hM)
        (IsConstructibleModuleObject.upperStar _ f.left
          (IsConstructibleModuleObject.upperStar _ g.left hM))
        ((upperStarCompOver ℓ f g).app M)).hom := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStarComp_hom_app_hom',
    singlePullbackIso_hom_hom, singleIso_hom_hom, ordinaryPullback_map_hom]
  exact leftDerivedFunctorFactorIso_hom_app_singleFunctor_obj (upperStarCompOver ℓ f g) M

end Single


section FrobeniusTrivialization

variable (ℓ : ℕ) [Fact ℓ.Prime]
  {X : Scheme.{u}} {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0)

/-- For `f = F ≫ g` with `F` the absolute `pⁿ`-power Frobenius of `X`, the identification
`f^* ≅ g^*` on module objects over `Λ` through the trivialization `F^* ≅ 𝟭`. -/
def frobeniusTrivialization (n : ℕ) {Y : Scheme.{u}} (g f : X ⟶ Y)
    (hf : f = X.iterateFrobenius hp hX n ≫ g) : (f)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  upperStarCongr (Profinite.padicAlgClRingObj ℓ) hf ≪≫ upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n) g ≪≫
    Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n) ≪≫ Functor.rightUnitor _

theorem frobeniusTrivialization_hom_app (n : ℕ) {Y : Scheme.{u}} (g f : X ⟶ Y)
    (hf : f = X.iterateFrobenius hp hX n ≫ g)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)) :
    (frobeniusTrivialization ℓ hp hX n g f hf).hom.app M =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) hf).hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n) g).hom.app M ≫
        (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom.app ((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) := by
  have h : frobeniusTrivialization ℓ hp hX n g f hf =
      upperStarCongr (Profinite.padicAlgClRingObj ℓ) hf ≪≫ upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n) g ≪≫
        Functor.isoWhiskerLeft _ (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n) ≪≫
        Functor.rightUnitor _ := rfl
  rw [h]
  exact NatTrans.comp_comp_whiskerLeft_rightUnitor_hom_app _ _ _ M

/-- Transport of the composition isomorphism along an equality of the first factor. -/
@[reassoc]
theorem upperStarComp_hom_app_comp_upperStarCongr_hom_app {Y Z : Scheme.{u}} {a a' : X ⟶ Y}
    (h : a = a') (g : Y ⟶ Z)
    (M : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) a g).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) h).hom.app ((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (congrArg (· ≫ g) h)).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) a' g).hom.app M := by
  subst h
  simp [upperStarCongr_self]

omit [Fact ℓ.Prime] in
theorem lowerStarIterateFrobeniusIso_inv_app_add (m n : ℕ)
    (G : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) :
    (ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX m).inv.app G ≫
      (ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX n).inv.app
        ((X.iterateFrobenius hp hX m)_*[Ab.{u + 1}].obj G) ≫
      (ProEtale.lowerStarComp Ab.{u + 1} (X.iterateFrobenius hp hX m)
        (X.iterateFrobenius hp hX n)).hom.app G ≫
      (ProEtale.lowerStarCongr Ab.{u + 1} (Scheme.iterateFrobenius_add hp X hX m n)).inv.app G =
    (ProEtale.lowerStarIterateFrobeniusIso Ab.{u + 1} hp hX (m + n)).inv.app G := by
  have h := congrArg (fun e ↦ (e.inv.app G))
    (ProEtale.lowerStarIterateFrobeniusIso_add Ab.{u + 1} hp hX n m)
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Category.assoc] at h
  erw [Category.id_comp] at h
  exact h

/-- The conjugates `𝟭 ⟶ F_*` of the Frobenius trivializations are compatible with the iterates
`F^{(m + n)} = F^{(m)} ≫ F^{(n)}`, from `ProEtale.lowerStarIterateFrobeniusIso_add`. -/
theorem conjugateEquiv_upperStarIterateFrobeniusIso_add (m n : ℕ) :
    conjugateEquiv Adjunction.id (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m))
        (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom ≫
      (Functor.rightUnitor _).inv ≫
      Functor.whiskerLeft _
        (conjugateEquiv Adjunction.id (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n))
          (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom) ≫
      (lowerStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m) (X.iterateFrobenius hp hX n)).hom ≫
      (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) (Scheme.iterateFrobenius_add hp X hX m n)).inv =
    conjugateEquiv Adjunction.id
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX (m + n)))
      (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX (m + n)).hom := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  apply Mod.hom_ext
  simp only [NatTrans.comp_app, Mod.comp_hom', Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, conjugateEquiv_upperStarIterateFrobeniusIso_hom_app_hom,
    lowerStarComp_hom_app_hom, lowerStarCongr_inv_app_hom, Category.id_comp]
  exact lowerStarIterateFrobeniusIso_inv_app_add hp hX m n _

/-- **Additivity of the Frobenius trivialization** of module objects:
`κ_{m+n} : F^{(m+n)*} ≅ (F^{(m)} ≫ F^{(n)})^* ≅ F^{(n)*} ⋙ F^{(m)*} ≅ F^{(m)*} ≅ 𝟭`, the
conjugate of `conjugateEquiv_upperStarIterateFrobeniusIso_add`. -/
theorem upperStarIterateFrobeniusIso_add_hom (m n : ℕ) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (Scheme.iterateFrobenius_add hp X hX m n)).hom ≫
      (upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m) (X.iterateFrobenius hp hX n)).hom ≫
      Functor.whiskerRight (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom
        (X.iterateFrobenius hp hX m)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ≫
      (Functor.leftUnitor _).hom ≫ (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom =
    (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX (m + n)).hom := by
  apply (conjugateEquiv Adjunction.id
    (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX (m + n)))).injective
  rw [← conjugateEquiv_upperStarIterateFrobeniusIso_add]
  have h₁ := congrArg Iso.hom (conjugateIsoEquiv_upperStarComp (Profinite.padicAlgClRingObj ℓ)
    (X.iterateFrobenius hp hX m) (X.iterateFrobenius hp hX n))
  have h₂ := congrArg Iso.hom
    (conjugateIsoEquiv_upperStarCongr (Profinite.padicAlgClRingObj ℓ) (Scheme.iterateFrobenius_add hp X hX m n))
  simp only [conjugateIsoEquiv_apply_hom] at h₁ h₂
  rw [← conjugateEquiv_comp _
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m ≫ X.iterateFrobenius hp hX n)),
    ← conjugateEquiv_comp _ ((upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n)).comp
      (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m))),
    ← conjugateEquiv_comp _
      (Adjunction.id.comp (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m))),
    ← conjugateEquiv_comp _ (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m)),
    conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight, h₁, h₂]
  simp only [Iso.symm_hom, Category.assoc]

theorem upperStarIterateFrobeniusIso_add_hom_app (m n : ℕ)
    (P : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX (m + n)).hom.app P =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (Scheme.iterateFrobenius_add hp X hX m n)).hom.app P ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX m) (X.iterateFrobenius hp hX n)).hom.app P ≫
        (X.iterateFrobenius hp hX m)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom.app P) ≫
        (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom.app P := by
  have h := NatTrans.congr_app (upperStarIterateFrobeniusIso_add_hom ℓ hp hX m n) P
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  exact h.symm

omit [Fact ℓ.Prime] in
/-- Naturality of a transformation `κ : F ⟶ 𝟭`, written with the identity functor removed. -/
@[reassoc]
theorem app_comp_eq_map_comp_app {C : Type*} [Category C] {F : C ⥤ C} (κ : F ⟶ 𝟭 C) {P Q : C}
    (φ : P ⟶ Q) : κ.app P ≫ φ = F.map φ ≫ κ.app Q :=
  (κ.naturality φ).symm

/-- Transport of the composition isomorphism along an equality of the second factor. -/
@[reassoc]
theorem upperStarComp_hom_app_comp_map_upperStarCongr_hom_app {Y Z : Scheme.{u}} (a : X ⟶ Y)
    {b b' : Y ⟶ Z} (h : b = b')
    (M : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) a b).hom.app M ≫ (a)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
        ((upperStarCongr (Profinite.padicAlgClRingObj ℓ) h).hom.app M) =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (congrArg (a ≫ ·) h)).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) a b').hom.app M := by
  subst h
  simp [upperStarCongr_self]

/-- Two chains of transports of the pullback along equalities with the same ends agree. -/
theorem upperStarCongr_chain {Y : Scheme.{u}} {f a b c d : X ⟶ Y} (p₁ : f = a) (p₂ : a = b)
    (q₁ : f = c) (q₂ : c = d) (q₃ : d = b)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)}
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)}
    (x : (b)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M ⟶ N) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₁).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₂).hom.app M ≫ x =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) q₁).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) q₂).hom.app M ≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) q₃).hom.app M ≫ x := by
  subst p₁ p₂ q₂ q₃
  simp [upperStarCongr_self]

/-- **(T3)** The Frobenius trivializations compose: for `f = F^{(m)} ≫ f'` and
`f' = F^{(n)} ≫ g`, the identification `f^* ≅ f'^* ≅ g^*` is the identification for
`f = F^{(m + n)} ≫ g`. -/
@[reassoc]
theorem frobeniusTrivialization_trans (m n : ℕ) {Y : Scheme.{u}} (g f' f : X ⟶ Y)
    (hm : f = X.iterateFrobenius hp hX m ≫ f') (hn : f' = X.iterateFrobenius hp hX n ≫ g)
    (h : f = X.iterateFrobenius hp hX (m + n) ≫ g)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)) :
    (frobeniusTrivialization ℓ hp hX m f' f hm).hom.app M ≫
        (frobeniusTrivialization ℓ hp hX n g f' hn).hom.app M =
      (frobeniusTrivialization ℓ hp hX (m + n) g f h).hom.app M := by
  rw [frobeniusTrivialization_hom_app, frobeniusTrivialization_hom_app,
    frobeniusTrivialization_hom_app, upperStarIterateFrobeniusIso_add_hom_app]
  simp only [Category.assoc]
  rw [app_comp_eq_map_comp_app_assoc (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom
      ((upperStarCongr (Profinite.padicAlgClRingObj ℓ) hn).hom.app M),
    upperStarComp_hom_app_comp_map_upperStarCongr_hom_app_assoc,
    app_comp_eq_map_comp_app_assoc (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom
      ((upperStarComp (Profinite.padicAlgClRingObj ℓ) (X.iterateFrobenius hp hX n) g).hom.app M),
    app_comp_eq_map_comp_app (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX m).hom _,
    upperStarComp_hom_app_comp_upperStarCongr_hom_app_assoc,
    upperStarComp_hom_app_comp_upperStarComp_hom_app_assoc]
  exact upperStarCongr_chain ℓ _ _ _ _ _ _

/-- Two chains of transports of the pullback along equalities with the same ends agree. -/
theorem upperStarCongr_chain₄₁ {Y : Scheme.{u}} {f a b c d : X ⟶ Y} (p₁ : f = a) (p₂ : a = b)
    (p₃ : b = c) (p₄ : c = d) (q : f = d)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)}
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)}
    (x : (d)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M ⟶ N) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₁).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₂).hom.app M ≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₃).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₄).hom.app M ≫ x =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) q).hom.app M ≫ x := by
  subst p₁ p₂ p₃ p₄
  simp [upperStarCongr_self]

/-- The associativity of the composition isomorphisms, solved for `(f ≫ g ≫ h)^*`. -/
@[reassoc]
theorem upperStarComp_hom_app_comp_map_upperStarComp_hom_app {Y Z V : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : Z ⟶ V)
    (M : Mod (Sheaf (Scheme.ProEt.topology V) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) V)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) f (g ≫ h)).hom.app M ≫
        (f)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map ((upperStarComp (Profinite.padicAlgClRingObj ℓ) g h).hom.app M) =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (Category.assoc f g h).symm).hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (f ≫ g) h).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) f g).hom.app
          ((h)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) := by
  rw [CondensedRing.upperStarComp_hom_app_comp_upperStarComp_hom_app,
    upperStarCongr_hom_app_trans_assoc, upperStarCongr_self, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- **(T2)** The Frobenius trivialization is compatible with precomposition: for
`f = F ≫ g` and any `g' : X ⟶ X` (which commutes with the absolute Frobenius), the
identification for `g' ≫ f = F ≫ (g' ≫ g)` is `g'^*` of the identification for `f`. -/
@[reassoc]
theorem frobeniusTrivialization_precomp (n : ℕ) (g' : X ⟶ X) {Y : Scheme.{u}} (g f : X ⟶ Y)
    (hf : f = X.iterateFrobenius hp hX n ≫ g)
    (h' : g' ≫ f = X.iterateFrobenius hp hX n ≫ (g' ≫ g))
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) g' f).hom.app M ≫
        (g')^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((frobeniusTrivialization ℓ hp hX n g f hf).hom.app M) =
      (frobeniusTrivialization ℓ hp hX n (g' ≫ g) (g' ≫ f) h').hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) g' g).hom.app M := by
  rw [frobeniusTrivialization_hom_app, frobeniusTrivialization_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [upperStarComp_hom_app_comp_map_upperStarCongr_hom_app_assoc,
    upperStarComp_hom_app_comp_map_upperStarComp_hom_app_assoc,
    upperStarComp_hom_app_comp_map_upperStarIterateFrobeniusIso_hom_app (Profinite.padicAlgClRingObj ℓ) hp hX hX n g',
    ← upperStarCongr_hom_app _ (Scheme.comp_iterateFrobenius hp g' hX hX n),
    upperStarComp_hom_app_comp_upperStarCongr_hom_app_assoc,
    upperStarComp_hom_app_comp_upperStarComp_hom_app_assoc,
    app_comp_eq_map_comp_app (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom _]
  exact upperStarCongr_chain₄₁ ℓ _ _ _ _ _ _

/-- Two chains of transports of the pullback along equalities with the same ends agree. -/
theorem upperStarCongr_chain₂₁ {Y : Scheme.{u}} {f a b : X ⟶ Y} (p₁ : f = a) (p₂ : a = b)
    (q : f = b)
    {M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)}
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)}
    (x : (b)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M ⟶ N) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₁).hom.app M ≫ (upperStarCongr (Profinite.padicAlgClRingObj ℓ) p₂).hom.app M ≫ x =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) q).hom.app M ≫ x := by
  subst p₁ p₂
  simp [upperStarCongr_self]

/-- **(T1)** The Frobenius trivialization is compatible with postcomposition by `h`. -/
theorem frobeniusTrivialization_postcomp (n : ℕ) {Y Z : Scheme.{u}} (g f : X ⟶ Y) (h : Y ⟶ Z)
    (hf : f = X.iterateFrobenius hp hX n ≫ g)
    (h' : f ≫ h = X.iterateFrobenius hp hX n ≫ (g ≫ h))
    (M : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) f h).hom.app M ≫
        (frobeniusTrivialization ℓ hp hX n g f hf).hom.app
          ((h)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) =
      (frobeniusTrivialization ℓ hp hX n (g ≫ h) (f ≫ h) h').hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) g h).hom.app M := by
  rw [frobeniusTrivialization_hom_app, frobeniusTrivialization_hom_app]
  simp only [Category.assoc]
  rw [upperStarComp_hom_app_comp_upperStarCongr_hom_app_assoc,
    app_comp_eq_map_comp_app (upperStarIterateFrobeniusIso (Profinite.padicAlgClRingObj ℓ) hp hX n).hom
      ((upperStarComp (Profinite.padicAlgClRingObj ℓ) g h).hom.app M),
    upperStarComp_hom_app_comp_map_upperStarComp_hom_app_assoc]
  exact (upperStarCongr_chain₂₁ ℓ _ _ _ _).symm

/-- The Frobenius trivialization only depends on the value of the exponent. -/
theorem frobeniusTrivialization_index_congr {n n' : ℕ} (e : n = n') {Y : Scheme.{u}}
    (g f : X ⟶ Y) (hf : f = X.iterateFrobenius hp hX n ≫ g)
    (hf' : f = X.iterateFrobenius hp hX n' ≫ g) :
    frobeniusTrivialization ℓ hp hX n g f hf = frobeniusTrivialization ℓ hp hX n' g f hf' := by
  subst e
  rfl

/-- The Frobenius trivializations of a composite: for `f₁ = F^{(n₁)} ≫ g₁` and
`f₂ = F^{(n₂)} ≫ g₂` (all endomorphisms of `X`), the identification for
`f₁ ≫ f₂ = F^{(N)} ≫ (g₁ ≫ g₂)`, `N = n₂ + n₁`, is the composite of those for `f₁`, `f₂`. -/
theorem frobeniusTrivialization_comp (n₁ n₂ N : ℕ) (hN : N = n₂ + n₁) (g₁ f₁ g₂ f₂ : X ⟶ X)
    (h₁ : f₁ = X.iterateFrobenius hp hX n₁ ≫ g₁) (h₂ : f₂ = X.iterateFrobenius hp hX n₂ ≫ g₂)
    (h₁₂ : f₁ ≫ f₂ = X.iterateFrobenius hp hX N ≫ (g₁ ≫ g₂))
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    (upperStarComp (Profinite.padicAlgClRingObj ℓ) f₁ f₂).hom.app M ≫
        (f₁)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((frobeniusTrivialization ℓ hp hX n₂ g₂ f₂ h₂).hom.app M) ≫
        (frobeniusTrivialization ℓ hp hX n₁ g₁ f₁ h₁).hom.app
          ((g₂)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) =
      (frobeniusTrivialization ℓ hp hX N (g₁ ≫ g₂) (f₁ ≫ f₂) h₁₂).hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) g₁ g₂).hom.app M := by
  have h' : f₁ ≫ f₂ = X.iterateFrobenius hp hX n₂ ≫ (f₁ ≫ g₂) := by
    rw [h₂, ← Category.assoc, Scheme.comp_iterateFrobenius hp f₁ hX hX n₂, Category.assoc]
  have h'' : f₁ ≫ g₂ = X.iterateFrobenius hp hX n₁ ≫ (g₁ ≫ g₂) := by
    rw [h₁, Category.assoc]
  rw [frobeniusTrivialization_index_congr ℓ hp hX hN (g₁ ≫ g₂) (f₁ ≫ f₂) h₁₂ (hN ▸ h₁₂),
    frobeniusTrivialization_precomp_assoc ℓ hp hX n₂ f₁ g₂ f₂ h₂ h',
    frobeniusTrivialization_postcomp ℓ hp hX n₁ g₁ f₁ g₂ h₁ h'',
    frobeniusTrivialization_trans_assoc ℓ hp hX n₂ n₁ (g₁ ≫ g₂) (f₁ ≫ g₂) (f₁ ≫ f₂) h' h''
      (hN ▸ h₁₂)]

/-- The Frobenius trivialization for `f₁₂ = f`, transported along `f₁₂ = f`. -/
theorem frobeniusTrivialization_source_congr (n : ℕ) {Y : Scheme.{u}} (g f f₁₂ : X ⟶ Y)
    (e : f₁₂ = f) (h : f₁₂ = X.iterateFrobenius hp hX n ≫ g)
    (h' : f = X.iterateFrobenius hp hX n ≫ g) :
    frobeniusTrivialization ℓ hp hX n g f₁₂ h =
      upperStarCongr (Profinite.padicAlgClRingObj ℓ) e ≪≫ frobeniusTrivialization ℓ hp hX n g f h' := by
  subst e
  rw [upperStarCongr_self, Iso.refl_trans]

/-- The Frobenius trivialization followed by the transport along `g = g'`. -/
theorem frobeniusTrivialization_target_congr (n : ℕ) {Y : Scheme.{u}} (g g' f : X ⟶ Y)
    (e : g = g') (h : f = X.iterateFrobenius hp hX n ≫ g)
    (h' : f = X.iterateFrobenius hp hX n ≫ g') :
    frobeniusTrivialization ℓ hp hX n g f h ≪≫ upperStarCongr (Profinite.padicAlgClRingObj ℓ) e =
      frobeniusTrivialization ℓ hp hX n g' f h' := by
  subst e
  rw [upperStarCongr_self, Iso.trans_refl]

/-- `frobeniusTrivialization_comp`, with the composite `f₁₂ = f₁ ≫ f₂` and `g₁₂ = g₁ ≫ g₂` written as separate
morphisms. -/
theorem frobeniusTrivialization_comp' (n₁ n₂ N : ℕ) (hN : N = n₂ + n₁)
    (g₁ f₁ g₂ f₂ g₁₂ f₁₂ : X ⟶ X) (ef : f₁₂ = f₁ ≫ f₂) (eg : g₁₂ = g₁ ≫ g₂)
    (h₁ : f₁ = X.iterateFrobenius hp hX n₁ ≫ g₁) (h₂ : f₂ = X.iterateFrobenius hp hX n₂ ≫ g₂)
    (h₁₂ : f₁₂ = X.iterateFrobenius hp hX N ≫ g₁₂)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) ef).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) f₁ f₂).hom.app M ≫
        (f₁)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((frobeniusTrivialization ℓ hp hX n₂ g₂ f₂ h₂).hom.app M) ≫
        (frobeniusTrivialization ℓ hp hX n₁ g₁ f₁ h₁).hom.app
          ((g₂)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) =
      (frobeniusTrivialization ℓ hp hX N g₁₂ f₁₂ h₁₂).hom.app M ≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) eg).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) g₁ g₂).hom.app M := by
  have hA : f₁ ≫ f₂ = X.iterateFrobenius hp hX N ≫ (g₁ ≫ g₂) := by
    rw [← ef, ← eg, h₁₂]
  have hB : f₁₂ = X.iterateFrobenius hp hX N ≫ (g₁ ≫ g₂) := ef.trans hA
  have t := congrArg (fun φ ↦ φ.hom.app M)
    (frobeniusTrivialization_target_congr ℓ hp hX N g₁₂ (g₁ ≫ g₂) f₁₂ eg h₁₂ hB)
  have s := congrArg (fun φ ↦ φ.hom.app M)
    (frobeniusTrivialization_source_congr ℓ hp hX N (g₁ ≫ g₂) (f₁ ≫ f₂) f₁₂ ef hB hA)
  simp only [Iso.trans_hom, NatTrans.comp_app] at t s
  rw [reassoc_of% t, s, Category.assoc,
    frobeniusTrivialization_comp ℓ hp hX n₁ n₂ N hN g₁ f₁ g₂ f₂ h₁ h₂ hA]

end FrobeniusTrivialization

section FibrePullback

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]

/-- `fibreFrobeniusPullbackIso` is the Frobenius trivialization on the geometric fibre. -/
theorem fibreFrobeniusPullbackIso_eq' (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    fibreFrobeniusPullbackIso (ℓ := ℓ) j Fj hFr =
      frobeniusTrivialization ℓ (X := (geometricFibre k X₀).base.left)
        (FiniteField.ringChar_prime k)
        (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * j)
        (fibreGaloisFrobenius k X₀ j).hom Fj.left hFr :=
  rfl

end FibrePullback

theorem upperStarCompOver_eq {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}}
    [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (e : (Φ ≫ Fj).left = Φ.left ≫ Fj.left) :
    upperStarCompOver ℓ Φ Fj =
      upperStarCongr (Profinite.padicAlgClRingObj ℓ) e ≪≫
        upperStarComp (Profinite.padicAlgClRingObj ℓ) Φ.left Fj.left := by
  rw [upperStarCongr_self, Iso.refl_trans]
  rfl

section FibreComp

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
theorem fibreGaloisFrobenius_succ_hom (j : ℕ) :
    (fibreGaloisFrobenius k X₀ (j + 1)).hom =
      (fibreGaloisFrobenius k X₀ 1).hom ≫ (fibreGaloisFrobenius k X₀ j).hom := by
  show ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ (j + 1)).asIso.hom =
    ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 1).asIso.hom ≫
      ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ j).asIso.hom
  rw [pow_succ, pow_one]
  rfl

/-- For the lifts of the Frobenius powers: `fibreFrobeniusPullbackIso` for `Φ ≫ Fj` is the composite of those for
`Φ` and `Fj`. -/
theorem fibreFrobeniusPullbackIso_comp (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom)
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (geometricFibre k X₀).base.left)) :
    (upperStarCompOver ℓ Φ Fj).hom.app M ≫
        (Φ.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map
          ((fibreFrobeniusPullbackIso j Fj hj).hom.app M) ≫
        (fibreFrobeniusPullbackIso 1 Φ h1).hom.app
          ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj M) =
      (fibreFrobeniusPullbackIso (j + 1) (Φ ≫ Fj) hs).hom.app M ≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius_succ_hom j)).hom.app M ≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom
          (fibreGaloisFrobenius k X₀ j).hom).hom.app M := by
  rw [upperStarCompOver_eq Φ Fj rfl, fibreFrobeniusPullbackIso_eq', fibreFrobeniusPullbackIso_eq',
    fibreFrobeniusPullbackIso_eq']
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  have key := frobeniusTrivialization_comp' ℓ (X := (geometricFibre k X₀).base.left)
    (FiniteField.ringChar_prime k)
    (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber (FiniteField.frobeniusExponent k * 1)
    (FiniteField.frobeniusExponent k * j) (FiniteField.frobeniusExponent k * (j + 1))
    (by rw [Nat.mul_one, Nat.mul_succ]) (fibreGaloisFrobenius k X₀ 1).hom Φ.left
    (fibreGaloisFrobenius k X₀ j).hom Fj.left (fibreGaloisFrobenius k X₀ (j + 1)).hom
    (Φ ≫ Fj).left rfl (fibreGaloisFrobenius_succ_hom j) h1 hj hs M
  exact key

end FibreComp

section IsoTrans

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y W : Scheme.{u}}

/-- On underlying sheaves, the inverse of the transport of the pushforward of module objects
along `f = f'` is that of the pushforward of sheaves. -/
theorem lowerStarCongr_inv_app_hom_eq {f f' : X ⟶ W} (h : f = f')
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    ((lowerStarCongr (Profinite.padicAlgClRingObj ℓ) h).inv.app M).hom = (ProEtale.lowerStarCongr Ab.{u + 1} h).inv.app M.X := by
  subst h
  rfl

theorem lowerStarCongr_hom_app_hom_eq {f f' : X ⟶ W} (h : f = f')
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    ((lowerStarCongr (Profinite.padicAlgClRingObj ℓ) h).hom.app M).hom = (ProEtale.lowerStarCongr Ab.{u + 1} h).hom.app M.X := by
  subst h
  rfl

/-- On underlying sheaves, the unit of the adjunction `(e⁻¹)_* ⊣ e_*` of module objects is the
unit of the pushforwards of sheaves along `e⁻¹` and `e`. -/
theorem lowerStarInvAdjunction_unit_app_hom (e : Y ≅ W)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    ((lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) e).unit.app M).hom =
      (ProEtale.lowerStarUnit Ab.{u + 1} e.inv_hom_id).app M.X := by
  rw [lowerStarInvAdjunction_unit_app, ProEtale.lowerStarUnit,
    ← ProEtale.lowerStarComp_trans_lowerStarCongr]
  simp only [Mod.comp_hom', lowerStarId_inv_app_hom_eq, lowerStarCongr_inv_app_hom_eq,
    lowerStarComp_inv_app_hom, Iso.trans_inv, NatTrans.comp_app]

/-- The units of the pushforwards along inverse isomorphisms compose. -/
theorem lowerStarInvAdjunction_unit_app_trans (a : X ≅ Y) (b : Y ≅ W) (E : X ≅ W)
    (hE : a.hom ≫ b.hom = E.hom) (hEi : b.inv ≫ a.inv = E.inv)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) E).unit.app M ≫
        (E.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hEi).inv.app M ≫
          (lowerStarComp (Profinite.padicAlgClRingObj ℓ) b.inv a.inv).inv.app M) =
      (lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) b).unit.app M ≫
        (b.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) a).unit.app ((b.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M)) ≫
        (lowerStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).hom.app _ ≫ (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hE).hom.app _ := by
  apply Mod.hom_ext
  have hF₁ := congrArg (fun e ↦ e.inv.app M.X)
    (ProEtale.lowerStarComp_trans_lowerStarCongr Ab.{u + 1} hEi)
  have hF₂ := congrArg (fun e ↦ e.hom.app ((a.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj ((b.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M)).X)
    (ProEtale.lowerStarComp_trans_lowerStarCongr Ab.{u + 1} hE)
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app] at hF₁ hF₂
  simp only [Mod.comp_hom', lowerStar_map_hom, lowerStarInvAdjunction_unit_app_hom,
    lowerStarComp_hom_app_hom, lowerStarComp_inv_app_hom, lowerStarCongr_inv_app_hom_eq,
    lowerStarCongr_hom_app_hom_eq, hF₁, hF₂]
  exact ProEtale.lowerStarUnit_app_comp_map_lowerStarFactor_inv Ab.{u + 1} a.inv_hom_id
    b.inv_hom_id E.inv_hom_id hE hEi M.X

/-- The units of the pushforwards along inverse isomorphisms compose (split form). -/
@[reassoc]
theorem lowerStarInvAdjunction_unit_app_trans' (a : X ≅ Y) (b : Y ≅ W) (E : X ≅ W)
    (hE : a.hom ≫ b.hom = E.hom) (hEi : b.inv ≫ a.inv = E.inv)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) E).unit.app M ≫
        (E.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hEi).inv.app M) ≫
        (E.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((lowerStarComp (Profinite.padicAlgClRingObj ℓ) b.inv a.inv).inv.app M) =
      (lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) b).unit.app M ≫
        (b.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) a).unit.app ((b.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M)) ≫
        (lowerStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).hom.app _ ≫ (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hE).hom.app _ := by
  rw [← Functor.map_comp]
  exact lowerStarInvAdjunction_unit_app_trans ℓ a b E hE hEi M

/-- The adjoint transpose of the identification `e^* ≅ (e⁻¹)_*` is the unit of the adjunction
`(e⁻¹)_* ⊣ e_*`. -/
@[reassoc]
theorem upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv (e : Y ≅ W)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) e.hom).unit.app M ≫
        (e.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) e).hom.app M) =
      (lowerStarInvAdjunction (Profinite.padicAlgClRingObj ℓ) e).unit.app M := by
  rw [upperStarIsoLowerStarInv_eq_leftAdjointUniq, Adjunction.unit_leftAdjointUniq_hom_app]

/-- The adjoint transpose of the composition isomorphism of pullbacks is the composition
isomorphism of pushforwards applied to the composite of the units. -/
@[reassoc]
theorem upperStarLowerStarAdjunction_unit_app_comp_map_upperStarComp {P Z : Scheme.{u}}
    (b : P ⟶ Z) (c : Z ⟶ W)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (b ≫ c)).unit.app M ≫
        (b ≫ c)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((upperStarComp (Profinite.padicAlgClRingObj ℓ) b c).hom.app M) =
      (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) c).unit.app M ≫
        (c)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) b).unit.app
          ((c)^*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M)) ≫
        (lowerStarComp (Profinite.padicAlgClRingObj ℓ) b c).hom.app _ := by
  have h := unit_conjugateEquiv ((CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) c).comp
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) b))
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) (b ≫ c)) (upperStarComp (Profinite.padicAlgClRingObj ℓ) b c).hom M
  rw [← conjugateIsoEquiv_apply_hom, CondensedRing.conjugateIsoEquiv_upperStarComp,
    Adjunction.comp_unit_app] at h
  rw [← h, Category.assoc]
  rfl

/-- The adjoint transpose of the transport of pullbacks along `f = g`. -/
@[reassoc]
theorem upperStarLowerStarAdjunction_unit_app_comp_map_upperStarCongr_inv {f g : X ⟶ W}
    (h : f = g)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) g).unit.app M ≫
        (g)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((upperStarCongr (Profinite.padicAlgClRingObj ℓ) h).inv.app M) =
      (CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) f).unit.app M ≫
        (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) h).hom.app _ := by
  subst h
  simp [CondensedRing.upperStarCongr, CondensedRing.lowerStarCongr]

/-- **Pseudofunctoriality of `e^* ≅ (e⁻¹)_*`** for module objects: the identifications are
compatible with the composition `E = a ≫ b` of isomorphisms of schemes. -/
theorem upperStarIsoLowerStarInv_hom_app_trans (a : X ≅ Y) (b : Y ≅ W) (E : X ≅ W)
    (hE : a.hom ≫ b.hom = E.hom) (hEi : b.inv ≫ a.inv = E.inv)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) E).hom.app M ≫
        (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hEi).inv.app M ≫ (lowerStarComp (Profinite.padicAlgClRingObj ℓ) b.inv a.inv).inv.app M =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) hE).inv.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).hom.app M ≫
        (a.hom)^*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) b).hom.app M) ≫
        (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) a).hom.app ((b.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M) := by
  apply ((CondensedRing.upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) E.hom).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv_assoc,
    lowerStarInvAdjunction_unit_app_trans' ℓ a b E hE hEi M, Functor.map_comp,
    upperStarLowerStarAdjunction_unit_app_comp_map_upperStarCongr_inv_assoc ℓ hE M,
    ← (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hE).hom.naturality, Functor.map_comp, Category.assoc,
    upperStarLowerStarAdjunction_unit_app_comp_map_upperStarComp_assoc ℓ a.hom b.hom M,
    ← (lowerStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).hom.naturality_assoc, Functor.comp_map,
    ← Functor.map_comp_assoc, Functor.map_comp (a.hom)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧, Adjunction.unit_naturality_assoc,
    upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv, Functor.map_comp,
    Category.assoc, upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv_assoc]
  simp only [Functor.comp_obj]

/-- The transport of pullbacks along `f = g` is inverse to that along `g = f`. -/
theorem upperStarCongr_hom_app_eq_inv_app {f g : X ⟶ W} (h : f = g) (h' : g = f)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) h).hom.app M = (upperStarCongr (Profinite.padicAlgClRingObj ℓ) h').inv.app M := by
  subst h
  rfl

/-- `upperStarIsoLowerStarInv_hom_app_trans`, solved for the composite through `E`. -/
@[reassoc]
theorem upperStarIsoLowerStarInv_hom_app_trans' (a : X ≅ Y) (b : Y ≅ W) (E : X ≅ W)
    (hE : E.hom = a.hom ≫ b.hom) (hEi : b.inv ≫ a.inv = E.inv)
    (M : Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) W)) :
    (upperStarCongr (Profinite.padicAlgClRingObj ℓ) hE).hom.app M ≫ (upperStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).hom.app M ≫
        (a.hom)^*⟦(Profinite.padicAlgClRingObj ℓ)⟧.map ((CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) b).hom.app M) ≫
        (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) a).hom.app ((b.inv)_*⟦(Profinite.padicAlgClRingObj ℓ)⟧.obj M) =
      (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) E).hom.app M ≫
        (lowerStarCongr (Profinite.padicAlgClRingObj ℓ) hEi).inv.app M ≫ (lowerStarComp (Profinite.padicAlgClRingObj ℓ) b.inv a.inv).inv.app M := by
  rw [upperStarCongr_hom_app_eq_inv_app ℓ hE hE.symm]
  exact (upperStarIsoLowerStarInv_hom_app_trans ℓ a b E hE.symm hEi M).symm

end IsoTrans

section PowOne

variable (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The identification `((Fr⁰)⁻¹)_* ≅ 𝟭` of `WeilSheaf.frobeniusPowIso _ 0`. -/
def frobeniusPowZeroComparison (G : AdicSheaf ℓ (geometricFibre k X₀).base.left) :
    ((((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv)_*ᵃ[ℓ].obj G) ≅ G :=
  (adicLowerStarCongr ℓ (g := ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv)
    (g' := 𝟙 _) rfl).app G ≪≫ (adicLowerStarId ℓ _).app G

/-- `(Fr¹)⁻¹ = (Fr⁰)⁻¹ ≫ Fr⁻¹`, the first factor of `WeilSheaf.frobeniusPowIso _ 1`. -/
def frobeniusPowOneCongr (G : AdicSheaf ℓ (geometricFibre k X₀).base.left) :
    ((fibreGaloisFrobenius k X₀ 1).inv)_*ᵃ[ℓ].obj G ≅
      ((((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv))_*ᵃ[ℓ].obj G :=
  (adicLowerStarCongr ℓ (g := (fibreGaloisFrobenius k X₀ 1).inv)
      (g' := ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv) rfl).app G

/-- The second factor of `WeilSheaf.frobeniusPowIso _ 1`. -/
def frobeniusPowOneComp (G : AdicSheaf ℓ (geometricFibre k X₀).base.left) :
    ((((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv))_*ᵃ[ℓ].obj G ≅
     ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv)_*ᵃ[ℓ].obj
       ((((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv)_*ᵃ[ℓ].obj G) :=
  (adicLowerStarComp ℓ (((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv)
    ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv)).symm.app G

/-- The canonical isomorphism `((Fr¹)⁻¹)_* ≅ (Fr⁻¹)_*` that starts the iterated Weil structure
`WeilSheaf.frobeniusPowIso _ 1`. -/
def frobeniusPowOneComparison (G : AdicSheaf ℓ (geometricFibre k X₀).base.left) :
    ((fibreGaloisFrobenius k X₀ 1).inv)_*ᵃ[ℓ].obj G ≅
      (WeilSheaf.frobeniusPullback k ℓ X₀).obj G :=
  frobeniusPowOneCongr k X₀ G ≪≫ frobeniusPowOneComp k X₀ G ≪≫
    (WeilSheaf.frobeniusPullback k ℓ X₀).mapIso (frobeniusPowZeroComparison k X₀ G)

/-- `WeilSheaf.frobeniusPowIso F 1` is `frobeniusPowOneComparison` followed by the Weil
structure. -/
theorem frobeniusPowIso_one (F : WeilSheaf k ℓ X₀) :
    F.frobeniusPowIso 1 = frobeniusPowOneComparison k X₀ F.obj.carrier ≪≫ F.obj.str :=
  rfl

end PowOne

section AdicCoherence

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z W : Scheme.{u}}

/-- The transport of the pushforward of `ℓ`-adic sheaves along `g = g` is the identity. -/
theorem adicLowerStarCongr_hom_app_rfl {g : X ⟶ Y} (h : g = g) (M : AdicSheaf ℓ X) :
    (adicLowerStarCongr ℓ h).hom.app M = 𝟙 _ := by
  apply Mod.hom_ext
  simp only [adicLowerStarCongr_hom_app_hom, ProEtale.lowerStarCongr_rfl, Iso.refl_hom,
    NatTrans.id_app, Mod.id_hom']
  rfl

/-- The inverse of the transport along `g = g'` is the transport along `g' = g`. -/
theorem adicLowerStarCongr_inv_app_eq {g g' : X ⟶ Y} (h : g = g') (M : AdicSheaf ℓ X) :
    (adicLowerStarCongr ℓ h).inv.app M = (adicLowerStarCongr ℓ h.symm).hom.app M := by
  subst h
  apply Mod.hom_ext
  simp only [adicLowerStarCongr_inv_app_hom, adicLowerStarCongr_hom_app_hom,
    ProEtale.lowerStarCongr_rfl, Iso.refl_hom, Iso.refl_inv]

/-- The composition isomorphism of pushforwards of `ℓ`-adic sheaves is natural in the second
morphism with respect to transports. -/
@[reassoc]
theorem adicLowerStarComp_inv_app_comp_adicLowerStarCongr_hom_app (g : X ⟶ Y) {f f' : Y ⟶ W}
    (h : f = f') (h' : g ≫ f = g ≫ f') (M : AdicSheaf ℓ X) :
    (adicLowerStarComp ℓ g f).inv.app M ≫ (adicLowerStarCongr ℓ h).hom.app ((g)_*ᵃ[ℓ].obj M) =
      (adicLowerStarCongr ℓ h').hom.app M ≫ (adicLowerStarComp ℓ g f').inv.app M := by
  subst h
  rw [adicLowerStarCongr_hom_app_rfl, adicLowerStarCongr_hom_app_rfl, Category.id_comp]
  exact Category.comp_id _

theorem lowerStarCongr_hom_app_trans_weil {g g' g'' : X ⟶ Y} (h₁ : g = g') (h₂ : g' = g'')
    (M : Sheaf (Scheme.ProEt.topology X) (WeilCoefficients.{u} ℓ)) :
    (ProEtale.lowerStarCongr (WeilCoefficients.{u} ℓ) h₁).hom.app M ≫
        (ProEtale.lowerStarCongr (WeilCoefficients.{u} ℓ) h₂).hom.app M =
      (ProEtale.lowerStarCongr (WeilCoefficients.{u} ℓ) (h₁.trans h₂)).hom.app M := by
  subst h₁ h₂
  simp

/-- The left unit law of the composition isomorphisms of pushforwards of `ℓ`-adic sheaves, for
a morphism `e` equal to the identity. -/
theorem adicLowerStarComp_inv_app_comp_map_adicLowerStarId_hom_app {e : Y ⟶ Y} (r : e = 𝟙 Y)
    (f : Y ⟶ W) (h' : e ≫ f = f) (M : AdicSheaf ℓ Y) :
    (adicLowerStarComp ℓ e f).inv.app M ≫
        (f)_*ᵃ[ℓ].map ((adicLowerStarCongr ℓ r).hom.app M ≫ (adicLowerStarId ℓ Y).hom.app M) =
      (adicLowerStarCongr ℓ h').hom.app M := by
  subst r
  rw [adicLowerStarCongr_hom_app_rfl, Category.id_comp ((adicLowerStarId ℓ Y).hom.app M),
    ← cancel_epi ((adicLowerStarComp ℓ (𝟙 Y) f).hom.app M), Iso.hom_inv_id_app_assoc]
  apply Mod.hom_ext
  simp only [Mod.comp_hom', adicLowerStarComp_hom_app_hom, adicLowerStar_map_hom,
    adicLowerStarId_hom_app_hom, adicLowerStarCongr_hom_app_hom,
    ProEtale.lowerStarComp_id_left_hom_app, Category.assoc, lowerStarCongr_hom_app_trans_weil]
  rw [ProEtale.lowerStarCongr_rfl]
  simp only [Iso.refl_hom, NatTrans.id_app]
  exact (Category.comp_id _).symm

/-- The compatibility of the two models with pushforwards is compatible with the transports. -/
@[reassoc]
theorem lowerStarCongr_inv_app_comp_adicLowerStarCompCondensedModIso_inv_app {g g' : X ⟶ Y}
    (h : g = g') (M : AdicSheaf ℓ X) :
    (CondensedRing.lowerStarCongr (Profinite.padicAlgClRingObj ℓ) h).inv.app
        ((adicSheafEquivCondensedMod ℓ X).functor.obj M) ≫
      (adicLowerStarCompCondensedModIso ℓ g).inv.app M =
    (adicLowerStarCompCondensedModIso ℓ g').inv.app M ≫
      (adicSheafEquivCondensedMod ℓ Y).functor.map ((adicLowerStarCongr ℓ h).inv.app M) := by
  subst h
  rw [adicLowerStarCongr_inv_app_eq, adicLowerStarCongr_hom_app_rfl,
    CategoryTheory.Functor.map_id]
  have h₀ : (CondensedRing.lowerStarCongr (Profinite.padicAlgClRingObj ℓ) (rfl : g = g)).inv.app
      ((adicSheafEquivCondensedMod ℓ X).functor.obj M) = 𝟙 _ := by
    simp [CondensedRing.lowerStarCongr]
  rw [h₀]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The compatibility of the two models with pushforwards is compatible with the composition
isomorphisms (inverse form of
`ProEtale.adicLowerStarCompCondensedModIso_hom_app_comp_lowerStarComp_inv_app`). -/
@[reassoc]
theorem lowerStarComp_inv_app_comp_map_adicLowerStarCompCondensedModIso_inv_app (g : X ⟶ Y)
    (f : Y ⟶ W) (c : AdicSheaf ℓ X) :
    (CondensedRing.lowerStarComp (Profinite.padicAlgClRingObj ℓ) g f).inv.app
        ((adicSheafEquivCondensedMod ℓ X).functor.obj c) ≫
      (f)_*⟦Profinite.padicAlgClRingObj ℓ⟧.map ((adicLowerStarCompCondensedModIso ℓ g).inv.app c) ≫
      (adicLowerStarCompCondensedModIso ℓ f).inv.app ((g)_*ᵃ[ℓ].obj c) =
    (adicLowerStarCompCondensedModIso ℓ (g ≫ f)).inv.app c ≫
      (adicSheafEquivCondensedMod ℓ W).functor.map ((adicLowerStarComp ℓ g f).inv.app c) := by
  rw [← cancel_epi ((adicLowerStarCompCondensedModIso ℓ (g ≫ f)).hom.app c),
    Iso.hom_inv_id_app_assoc,
    reassoc_of% (adicLowerStarCompCondensedModIso_hom_app_comp_lowerStarComp_inv_app g f c)]
  simp only [Functor.comp_obj, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Category.comp_id]

end AdicCoherence

section CondensedPowGeneral

variable (ℓ : ℕ) [Fact ℓ.Prime] {B : Scheme.{u}}

/-- For an automorphism `e` of `B` and an isomorphism `φ : (e⁻¹)_* F ≅ F` of `ℓ`-adic sheaves, the
isomorphism `e^* F ≅ F` of the condensed carriers: `e^* ≅ (e⁻¹)_*` and the compatibility of the
two models with pushforward. -/
def condensedPullbackIso (e : B ≅ B) (F₀ : AdicSheaf ℓ B) (φ : (e.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀) :
    (e.hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≅ (adicSheafEquivCondensedMod ℓ B).functor.obj F₀ :=
  (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) e).app ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≪≫
    (adicLowerStarCompCondensedModIso ℓ e.inv).symm.app F₀ ≪≫ (adicSheafEquivCondensedMod ℓ B).functor.mapIso φ

theorem condensedPullbackIso_eq_trans (e : B ≅ B) (F₀ : AdicSheaf ℓ B)
    (φ : (e.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀) :
    condensedPullbackIso ℓ e F₀ φ =
      (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) e).app ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≪≫
        (adicLowerStarCompCondensedModIso ℓ e.inv).symm.app F₀ ≪≫ (adicSheafEquivCondensedMod ℓ B).functor.mapIso φ :=
  rfl

/-- The components of `condensedPullbackIso`. -/
theorem condensedPullbackIso_hom (e : B ≅ B) (F₀ : AdicSheaf ℓ B)
    (φ : (e.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀) :
    (condensedPullbackIso ℓ e F₀ φ).hom =
      (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) e).hom.app ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≫
        (adicLowerStarCompCondensedModIso ℓ e.inv).inv.app F₀ ≫ (adicSheafEquivCondensedMod ℓ B).functor.map φ.hom := by
  rw [condensedPullbackIso_eq_trans, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom]

/-- `condensedPullbackIso` is compatible with composition `e = a ≫ b` of automorphisms. -/
theorem condensedPullbackIso_trans (a b e : B ≅ B) (hE : e.hom = a.hom ≫ b.hom)
    (hEi : b.inv ≫ a.inv = e.inv) (F₀ : AdicSheaf ℓ B) (φa : (a.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀)
    (φb : (b.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀) (φe : (e.inv)_*ᵃ[ℓ].obj F₀ ≅ F₀)
    (h : (adicLowerStarCongr ℓ hEi).inv.app F₀ ≫ (adicLowerStarComp ℓ b.inv a.inv).inv.app F₀ ≫
      (a.inv)_*ᵃ[ℓ].map φb.hom ≫ φa.hom = φe.hom) :
    condensedPullbackIso ℓ e F₀ φe =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) hE).app ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≪≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) a.hom b.hom).app ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀) ≪≫
        (a.hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso (condensedPullbackIso ℓ b F₀ φb) ≪≫
        condensedPullbackIso ℓ a F₀ φa := by
  have n₃ := (adicLowerStarCompCondensedModIso ℓ a.inv).inv.naturality φb.hom
  simp only [Functor.comp_map] at n₃
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom,
    condensedPullbackIso_hom, condensedPullbackIso_hom, condensedPullbackIso_hom, ← h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc ((a.hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧),
    (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) a).hom.naturality_assoc, Functor.map_comp,
    Category.assoc, (CondensedRing.upperStarIsoLowerStarInv (Profinite.padicAlgClRingObj ℓ) a).hom.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [upperStarIsoLowerStarInv_hom_app_trans'_assoc ℓ a b e hE hEi ((adicSheafEquivCondensedMod ℓ B).functor.obj F₀),
    reassoc_of% n₃,
    lowerStarComp_inv_app_comp_map_adicLowerStarCompCondensedModIso_inv_app_assoc ℓ
      b.inv a.inv F₀,
    lowerStarCongr_inv_app_comp_adicLowerStarCompCondensedModIso_inv_app_assoc ℓ hEi F₀]

end CondensedPowGeneral

section CondensedPow

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fact (ringChar k ≠ ℓ)] in
/-- The canonical isomorphism `((Fr¹)⁻¹)_* ≅ (Fr⁻¹)_*` is natural. -/
@[reassoc]
theorem frobeniusPowOneComparison_hom_naturality
    {G G' : AdicSheaf ℓ (geometricFibre k X₀).base.left} (φ : G ⟶ G') :
    ((fibreGaloisFrobenius k X₀ 1).inv)_*ᵃ[ℓ].map φ ≫ (frobeniusPowOneComparison k X₀ G').hom =
      (frobeniusPowOneComparison k X₀ G).hom ≫ (WeilSheaf.frobeniusPullback k ℓ X₀).map φ := by
  simp only [frobeniusPowOneComparison, frobeniusPowOneCongr, frobeniusPowOneComp,
    frobeniusPowZeroComparison, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  simp only [Functor.comp_map, ← Functor.map_comp]
  congr 2
  rw [NatTrans.naturality_assoc, NatTrans.naturality]
  rfl

omit [Fact (ringChar k ≠ ℓ)] in
/-- The canonical part of the recursion of `WeilSheaf.frobeniusPowIso`: the transports and
composition isomorphisms for `(Fr^{j+1})⁻¹ = (Frʲ)⁻¹ ≫ Fr⁻¹` and
`(Fr^{j+1})⁻¹ = (Frʲ)⁻¹ ≫ (Fr¹)⁻¹` differ by `frobeniusPowOneComparison`. -/
@[reassoc]
theorem adicLowerStarCongr_hom_app_comp_adicLowerStarComp_inv_app_frobenius (j : ℕ)
    (p : (fibreGaloisFrobenius k X₀ (j + 1)).inv =
      (fibreGaloisFrobenius k X₀ j).inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv)
    (hEi : (fibreGaloisFrobenius k X₀ j).inv ≫ (fibreGaloisFrobenius k X₀ 1).inv =
      (fibreGaloisFrobenius k X₀ (j + 1)).inv)
    (G : AdicSheaf ℓ (geometricFibre k X₀).base.left) :
    (adicLowerStarCongr ℓ p).hom.app G ≫
        (adicLowerStarComp ℓ (fibreGaloisFrobenius k X₀ j).inv
          (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv).inv.app G =
      (adicLowerStarCongr ℓ hEi).inv.app G ≫
        (adicLowerStarComp ℓ (fibreGaloisFrobenius k X₀ j).inv
          (fibreGaloisFrobenius k X₀ 1).inv).inv.app G ≫
        (frobeniusPowOneComparison k X₀
          (((fibreGaloisFrobenius k X₀ j).inv)_*ᵃ[ℓ].obj G)).hom := by
  have r : ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv = 𝟙 _ := rfl
  have h' : ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv ≫
      (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv =
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv := Category.id_comp _
  have q : (fibreGaloisFrobenius k X₀ 1).inv =
      ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ 0).asIso.inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv := rfl
  simp only [frobeniusPowOneComparison, frobeniusPowOneCongr, frobeniusPowOneComp,
    frobeniusPowZeroComparison, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
  erw [adicLowerStarComp_inv_app_comp_map_adicLowerStarId_hom_app ℓ r
    (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv h'
    (((fibreGaloisFrobenius k X₀ j).inv)_*ᵃ[ℓ].obj G)]
  have hq : (fibreGaloisFrobenius k X₀ 1).inv =
      (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv := q.trans h'
  have h'' : (fibreGaloisFrobenius k X₀ j).inv ≫ (fibreGaloisFrobenius k X₀ 1).inv =
      (fibreGaloisFrobenius k X₀ j).inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv := by rw [hq]
  erw [adicLowerStarComp_inv_app_comp_adicLowerStarCongr_hom_app ℓ
    (fibreGaloisFrobenius k X₀ j).inv hq h'' G]

omit [Fact (ringChar k ≠ ℓ)] in
theorem fibreGaloisFrobenius_succ_inv (j : ℕ) :
    (fibreGaloisFrobenius k X₀ j).inv ≫ (fibreGaloisFrobenius k X₀ 1).inv =
      (fibreGaloisFrobenius k X₀ (j + 1)).inv := by
  rw [← cancel_epi (fibreGaloisFrobenius k X₀ (j + 1)).hom, Iso.hom_inv_id,
    fibreGaloisFrobenius_succ_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- The recursion of the iterated Weil structure on the adic side: `φ_{j+1}` is `φ₁` after the
pushforward of `φ_j` along `(Fr¹)⁻¹`. -/
theorem frobeniusPowIso_succ_hom_eq (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    (adicLowerStarCongr ℓ (fibreGaloisFrobenius_succ_inv (k := k) (X₀ := X₀) j)).inv.app
          F.obj.carrier ≫
        (adicLowerStarComp ℓ (fibreGaloisFrobenius k X₀ j).inv
          (fibreGaloisFrobenius k X₀ 1).inv).inv.app F.obj.carrier ≫
        ((fibreGaloisFrobenius k X₀ 1).inv)_*ᵃ[ℓ].map (F.frobeniusPowIso j).hom ≫
        (F.frobeniusPowIso 1).hom =
      (F.frobeniusPowIso (j + 1)).hom := by
  have hq : (fibreGaloisFrobenius k X₀ 1).inv =
      (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv := Category.id_comp _
  have p : (fibreGaloisFrobenius k X₀ (j + 1)).inv =
      (fibreGaloisFrobenius k X₀ j).inv ≫
        (X₀ ↘ Spec (.of k)).geometricGaloisFrobenius.asIso.inv :=
    (fibreGaloisFrobenius_succ_inv j).symm.trans
      (congrArg (fun x ↦ (fibreGaloisFrobenius k X₀ j).inv ≫ x) hq)
  rw [frobeniusPowIso_one, Iso.trans_hom,
    frobeniusPowOneComparison_hom_naturality_assoc (F.frobeniusPowIso j).hom,
    ← adicLowerStarCongr_hom_app_comp_adicLowerStarComp_inv_app_frobenius_assoc j p
      (fibreGaloisFrobenius_succ_inv j) F.obj.carrier]
  simp only [WeilSheaf.frobeniusPowIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom]

theorem condensedFrobeniusPowIso_eq_condensedPullbackIso (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    condensedFrobeniusPowIso F j =
      condensedPullbackIso ℓ (fibreGaloisFrobenius k X₀ j) F.obj.carrier (F.frobeniusPowIso j) :=
  rfl

/-- **Recursion of the condensed iterated Weil structure**: `φ_{j+1} = φ₁ ∘ (Fr¹)^* φ_j` on the
condensed carrier, through `(Fr^{j+1})^* = (Fr¹ ≫ Frʲ)^* ≅ (Fr¹)^* ∘ (Frʲ)^*`. -/
theorem condensedFrobeniusPowIso_succ (F : WeilSheaf k ℓ X₀) (j : ℕ) :
    condensedFrobeniusPowIso F (j + 1) =
      (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius_succ_hom j)).app (condensedCarrier F) ≪≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom
          (fibreGaloisFrobenius k X₀ j).hom).app (condensedCarrier F) ≪≫
        ((fibreGaloisFrobenius k X₀ 1).hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso (condensedFrobeniusPowIso F j) ≪≫
        condensedFrobeniusPowIso F 1 := by
  rw [condensedFrobeniusPowIso_eq_condensedPullbackIso,
    condensedFrobeniusPowIso_eq_condensedPullbackIso,
    condensedFrobeniusPowIso_eq_condensedPullbackIso]
  exact condensedPullbackIso_trans ℓ (fibreGaloisFrobenius k X₀ 1) (fibreGaloisFrobenius k X₀ j)
    (fibreGaloisFrobenius k X₀ (j + 1)) (fibreGaloisFrobenius_succ_hom j)
    (fibreGaloisFrobenius_succ_inv j) F.obj.carrier _ _ _ (frobeniusPowIso_succ_hom_eq F j)

end CondensedPow

section WeilCocycle

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

omit [Finite k] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
/-- Isomorphisms placed in degree zero compose. -/
theorem singleIso_trans
    {M N P : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N)
    (hP : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) P) (a : M ≅ N) (b : N ≅ P) :
    singleIso hM hN a ≪≫ singleIso hN hP b = singleIso hM hP (a ≪≫ b) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, singleIso_hom_hom, singleIso_hom_hom,
    singleIso_hom_hom, Iso.trans_hom, Functor.map_comp]

omit [Finite k] in
/-- The identification of the derived pullback in degree zero is natural. -/
theorem ordinaryPullback_mapIso_singleIso_trans_singlePullbackIso (f : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    {M N : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N) (u : M ≅ N) :
    (ordinaryPullback ℓ f).mapIso (singleIso hM hN u) ≪≫ singlePullbackIso N hN f =
      singlePullbackIso M hM f ≪≫
        singleIso (IsConstructibleModuleObject.upperStar _ f.left hM)
          (IsConstructibleModuleObject.upperStar _ f.left hN) ((f.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
    ordinaryPullback_map_hom, singlePullbackIso_hom_hom, singleIso_hom_hom]
  have n := ((upperStar (Profinite.padicAlgClRingObj ℓ) f.left).singleFunctorCompLeftDerivedFunctorIso).hom.naturality u.hom
  simp only [Functor.comp_map] at n
  exact n

omit [Finite k] in
/-- `singlePullbackIso_comp` at the level of isomorphisms. -/
theorem singlePullbackIso_comp_iso
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M) (f g : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base) :
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).app
        ⟨(DerivedCategory.singleFunctor _ 0).obj M,
          boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ ≪≫
      (ordinaryPullback ℓ f).mapIso (singlePullbackIso M hM g) ≪≫
      singlePullbackIso _ (IsConstructibleModuleObject.upperStar _ g.left hM) f =
    singlePullbackIso M hM (f ≫ g) ≪≫
      singleIso (IsConstructibleModuleObject.upperStar _ (f ≫ g).left hM)
        (IsConstructibleModuleObject.upperStar _ f.left
          (IsConstructibleModuleObject.upperStar _ g.left hM))
        ((upperStarCompOver ℓ f g).app M) := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact singlePullbackIso_comp M hM f g

omit [Finite k] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
theorem singleIso_trans_assoc
    {M N P : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N)
    (hP : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) P) (a : M ≅ N) (b : N ≅ P)
    {Z : Realized ℓ (geometricFibre k X₀).base.left} (x : _ ≅ Z) :
    singleIso hM hN a ≪≫ singleIso hN hP b ≪≫ x = singleIso hM hP (a ≪≫ b) ≪≫ x := by
  rw [← Iso.trans_assoc, singleIso_trans]

omit [Finite k] in
theorem ordinaryPullback_mapIso_singleIso_trans_singlePullbackIso_assoc (f : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    {M N : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left)}
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M)
    (hN : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) N) (u : M ≅ N)
    {Z : Realized ℓ (geometricFibre k X₀).base.left} (x : _ ≅ Z) :
    (ordinaryPullback ℓ f).mapIso (singleIso hM hN u) ≪≫ singlePullbackIso N hN f ≪≫ x =
      singlePullbackIso M hM f ≪≫
        singleIso (IsConstructibleModuleObject.upperStar _ f.left hM)
          (IsConstructibleModuleObject.upperStar _ f.left hN) ((f.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u) ≪≫ x := by
  rw [← Iso.trans_assoc, ordinaryPullback_mapIso_singleIso_trans_singlePullbackIso,
    Iso.trans_assoc]

omit [Finite k] in
theorem singlePullbackIso_comp_iso_assoc
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1}) (rationalRing ℓ (geometricFibre k X₀).base.left))
    (hM : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) M) (f g : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    {Z : Realized ℓ (geometricFibre k X₀).base.left} (x : _ ≅ Z) :
    (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g).app
        ⟨(DerivedCategory.singleFunctor _ 0).obj M,
          boundedConstructible_singleFunctor_obj _ _ 0 _ hM⟩ ≪≫
      (ordinaryPullback ℓ f).mapIso (singlePullbackIso M hM g) ≪≫
      singlePullbackIso _ (IsConstructibleModuleObject.upperStar _ g.left hM) f ≪≫ x =
    singlePullbackIso M hM (f ≫ g) ≪≫
      singleIso (IsConstructibleModuleObject.upperStar _ (f ≫ g).left hM)
        (IsConstructibleModuleObject.upperStar _ f.left
          (IsConstructibleModuleObject.upperStar _ g.left hM))
        ((upperStarCompOver ℓ f g).app M) ≪≫ x := by
  have := congrArg (· ≪≫ x) (singlePullbackIso_comp_iso M hM f g)
  simpa only [Iso.trans_assoc] using this

variable [Fact (ringChar k ≠ ℓ)]

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [Fact (ringChar k ≠ ℓ)] in
/-- The naturality of `fibreFrobeniusPullbackIso`, at the level of isomorphisms. -/
theorem mapIso_trans_fibreFrobeniusPullbackIso_app_assoc (j : ℕ) (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    {M N W : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (geometricFibre k X₀).base.left)} (u : M ≅ N)
    (x : ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj N) ≅ W) :
    (Fj.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u ≪≫ (fibreFrobeniusPullbackIso j Fj hj).app N ≪≫ x =
      (fibreFrobeniusPullbackIso j Fj hj).app M ≪≫
        ((fibreGaloisFrobenius k X₀ j).hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u ≪≫ x := by
  have e : (Fj.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u ≪≫ (fibreFrobeniusPullbackIso j Fj hj).app N =
      (fibreFrobeniusPullbackIso j Fj hj).app M ≪≫
        ((fibreGaloisFrobenius k X₀ j).hom)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso u := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    exact (fibreFrobeniusPullbackIso j Fj hj).hom.naturality u.hom
  have := congrArg (· ≪≫ x) e
  simpa only [Iso.trans_assoc] using this

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [Fact (ringChar k ≠ ℓ)] in
/-- `fibreFrobeniusPullbackIso_comp` at the level of isomorphisms. -/
theorem fibreFrobeniusPullbackIso_comp_iso (j : ℕ) (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom)
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (geometricFibre k X₀).base.left)) :
    (upperStarCompOver ℓ Φ Fj).app M ≪≫ (Φ.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso ((fibreFrobeniusPullbackIso j Fj hj).app M) ≪≫
        (fibreFrobeniusPullbackIso 1 Φ h1).app ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj M) =
      (fibreFrobeniusPullbackIso (j + 1) (Φ ≫ Fj) hs).app M ≪≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius_succ_hom j)).app M ≪≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom
          (fibreGaloisFrobenius k X₀ j).hom).app M := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact fibreFrobeniusPullbackIso_comp j Φ Fj h1 hj hs M

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [Fact (ringChar k ≠ ℓ)] in
theorem fibreFrobeniusPullbackIso_comp_iso_assoc (j : ℕ) (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom)
    (M : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (geometricFibre k X₀).base.left))
    {W : Mod (Sheaf (Scheme.ProEt.topology (geometricFibre k X₀).base.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (geometricFibre k X₀).base.left)}
    (x : ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom).obj
      ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj M)) ≅ W) :
    (upperStarCompOver ℓ Φ Fj).app M ≪≫ (Φ.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso ((fibreFrobeniusPullbackIso j Fj hj).app M) ≪≫
        (fibreFrobeniusPullbackIso 1 Φ h1).app ((upperStar (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ j).hom).obj M) ≪≫ x =
      (fibreFrobeniusPullbackIso (j + 1) (Φ ≫ Fj) hs).app M ≪≫
        (upperStarCongr (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius_succ_hom j)).app M ≪≫
        (upperStarComp (Profinite.padicAlgClRingObj ℓ) (fibreGaloisFrobenius k X₀ 1).hom
          (fibreGaloisFrobenius k X₀ j).hom).app M ≪≫ x := by
  have := congrArg (· ≪≫ x) (fibreFrobeniusPullbackIso_comp_iso j Φ Fj h1 hj hs M)
  simpa only [Iso.trans_assoc] using this

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
/-- The Weil structure of the condensed carrier for `Φ ≫ Fj` is the pasting of those
for `Φ` and `Fj`. -/
theorem fibreFrobeniusPullbackIso_trans_condensedFrobeniusPowIso_comp (F : WeilSheaf k ℓ X₀)
    (j : ℕ) (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom) :
    (fibreFrobeniusPullbackIso (j + 1) (Φ ≫ Fj) hs).app (condensedCarrier F) ≪≫
        condensedFrobeniusPowIso F (j + 1) =
      (upperStarCompOver ℓ Φ Fj).app (condensedCarrier F) ≪≫
        (Φ.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧.mapIso ((fibreFrobeniusPullbackIso j Fj hj).app (condensedCarrier F) ≪≫
          condensedFrobeniusPowIso F j) ≪≫
        (fibreFrobeniusPullbackIso 1 Φ h1).app (condensedCarrier F) ≪≫ condensedFrobeniusPowIso F 1 := by
  rw [Functor.mapIso_trans, Iso.trans_assoc, mapIso_trans_fibreFrobeniusPullbackIso_app_assoc,
    fibreFrobeniusPullbackIso_comp_iso_assoc, condensedFrobeniusPowIso_succ]

theorem derivedFrobeniusIso_eq_trans (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) (condensedCarrier F)) (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFr : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom) :
    derivedFrobeniusIso F hF j Fj hFr =
      singlePullbackIso (condensedCarrier F) hF Fj ≪≫
        singleIso (M := (upperStar (Profinite.padicAlgClRingObj ℓ) Fj.left).obj (condensedCarrier F))
          (IsConstructibleModuleObject.upperStar _ Fj.left hF) hF
          ((fibreFrobeniusPullbackIso j Fj hFr).app (condensedCarrier F) ≪≫
            condensedFrobeniusPowIso F j) :=
  rfl

/-- **The Weil cocycle** of the derived carrier, at the level of isomorphisms: the Weil structure
for `Φ ≫ Fj` is the pasting of those for `Φ` and `Fj`. -/
theorem derivedFrobeniusIso_comp_iso (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) (condensedCarrier F)) (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom) :
    derivedFrobeniusIso F hF (j + 1) (Φ ≫ Fj) hs =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ Φ Fj).app (derivedCarrier F hF) ≪≫
        (ordinaryPullback ℓ Φ).mapIso (derivedFrobeniusIso F hF j Fj hj) ≪≫
        derivedFrobeniusIso F hF 1 Φ h1 := by
  rw [derivedFrobeniusIso_eq_trans, derivedFrobeniusIso_eq_trans, derivedFrobeniusIso_eq_trans,
    Functor.mapIso_trans, Iso.trans_assoc,
    ordinaryPullback_mapIso_singleIso_trans_singlePullbackIso_assoc,
    singlePullbackIso_comp_iso_assoc, singleIso_trans_assoc, singleIso_trans,
    fibreFrobeniusPullbackIso_trans_condensedFrobeniusPowIso_comp F j Φ Fj h1 hj hs,
    Iso.trans_assoc]

/-- **The Weil cocycle** of the derived carrier. -/
theorem derivedFrobeniusIso_comp_hom (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left) (condensedCarrier F)) (j : ℕ)
    (Φ Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (h1 : Φ.left = fibreAbsoluteFrobenius k X₀ 1 ≫ (fibreGaloisFrobenius k X₀ 1).hom)
    (hj : Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom)
    (hs : (Φ ≫ Fj).left =
      fibreAbsoluteFrobenius k X₀ (j + 1) ≫ (fibreGaloisFrobenius k X₀ (j + 1)).hom) :
    (derivedFrobeniusIso F hF (j + 1) (Φ ≫ Fj) hs).hom =
      (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ Φ Fj).hom.app (derivedCarrier F hF) ≫
        (ordinaryPullback ℓ Φ).map (derivedFrobeniusIso F hF j Fj hj).hom ≫
        (derivedFrobeniusIso F hF 1 Φ h1).hom := by
  rw [derivedFrobeniusIso_comp_iso F hF j Φ Fj h1 hj hs, Iso.trans_hom, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom]

end WeilCocycle

end Langlands.Geometry.LambdaAdicWeilSheaf
