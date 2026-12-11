import Langlands.Geometry.LambdaAdicRealizationDegreeZero
import WeilConjectures.TraceFormula.PointFiberFunctorIntegral

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing

noncomputable local instance (priority := 30000) pointStalkDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section GradedZero

open Functor.LaxMonoidal

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k ≠ ℓ)]

/-- The unit of `D(Mod_{ℚ̲̄_ℓ,s})` is the unit module placed in degree zero. -/
noncomputable def unitSingleIso :
    𝟙_ (DerivedCategory (PointMod ℓ k)) ≅
      (DerivedCategory.singleFunctor (PointMod ℓ k) 0).obj (𝟙_ (PointMod ℓ k)) :=
  (DerivedCategory.quotientCompQhIso (PointMod ℓ k)).app
    ((HomologicalComplex.single (PointMod ℓ k) (ComplexShape.up ℤ) 0).obj (𝟙_ _))

theorem ringHom_ofBijective_symm_apply {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (hf : Function.Bijective f) (x : S) :
    f ((RingEquiv.ofBijective f hf).symm x) = x :=
  (RingEquiv.ofBijective f hf).apply_symm_apply x

@[reassoc]
theorem pointScalar_comp_unitSingleIso (c : PadicAlgCl ℓ) :
    (pointScalar ℓ k c).asHom ≫ (unitSingleIso ℓ k).hom =
      (unitSingleIso ℓ k).hom ≫
        (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map (pointUnitEndRingHom ℓ k c).asHom := by
  have h := (DerivedCategory.quotientCompQhIso (PointMod ℓ k)).hom.naturality
    ((HomologicalComplex.single (PointMod ℓ k) (ComplexShape.up ℤ) 0).map
      (pointUnitEndRingHom ℓ k c).asHom)
  have : IsIso (ε (DerivedCategory.Qh (C := PointMod ℓ k))) := inferInstanceAs (IsIso (𝟙 _))
  have hι : Function.Bijective
      ((ProEtale.boundedConstructible (ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ)
        (point k).left)).ι.mapEndRingHom
          (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧))) :=
    ((ObjectProperty.fullyFaithfulι _).mulEquivEnd _).bijective
  have hy : padicAlgClUnitEndRingHom ℓ (point k) c =
      (RingEquiv.ofBijective _ hι).symm
        ((asIso (ε (DerivedCategory.Qh (C := PointMod ℓ k)))).symm.conjRingEquiv
          ((HomologicalComplex.single (PointMod ℓ k) (ComplexShape.up ℤ) 0 ⋙
            HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).mapEndRingHom
              (Mod.regular (ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point k).left))
                (pointUnitEndRingHom ℓ k c))) := rfl
  have hε : ε (DerivedCategory.Qh (C := PointMod ℓ k)) = 𝟙 _ := rfl
  change (((ProEtale.boundedConstructible (ProEtale.condensedRingObj
      (Profinite.padicAlgClRingObj ℓ) (point k).left)).ι.mapEndRingHom
        (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)))
          (padicAlgClUnitEndRingHom ℓ (point k) c)).asHom ≫ _ = _
  rw [hy, ringHom_ofBijective_symm_apply, Iso.conjRingEquiv_apply]
  simp only [Iso.symm_inv, Iso.symm_hom, asIso_hom, asIso_inv,
    Functor.mapEndRingHom_apply_asHom, hε, IsIso.inv_id, Category.id_comp]
  erw [Category.comp_id]
  exact h

variable [IsSepClosed k]

/-- The ring map `ℚ̄_ℓ →+* ULift ℚ̄_ℓ` along which the global sections over the point are viewed
as `ℚ̄_ℓ`-modules. -/
noncomputable abbrev uliftScalars : PadicAlgCl ℓ →+* ULift.{u + 1} (PadicAlgCl ℓ) :=
  ULift.ringEquiv.symm.toRingHom

/-- A global section over the point, viewed through `uliftScalars`, as a morphism. -/
noncomputable def pointSectionsHom {M : PointMod ℓ k}
    (g : (ModuleCat.restrictScalars (uliftScalars ℓ)).obj ((pointSections ℓ k).obj M)) :
    𝟙_ (PointMod ℓ k) ⟶ M :=
  g

/-- A morphism from the unit as a global section over the point, viewed through
`uliftScalars`. -/
noncomputable def pointSectionsMk {M : PointMod ℓ k} (g : 𝟙_ (PointMod ℓ k) ⟶ M) :
    (ModuleCat.restrictScalars (uliftScalars ℓ)).obj ((pointSections ℓ k).obj M) :=
  g

omit [IsSepClosed k] [Fact (ringChar k ≠ ℓ)] in
lemma pointSectionsHom_smul {M : PointMod ℓ k} (c : PadicAlgCl ℓ)
    (g : (ModuleCat.restrictScalars (uliftScalars ℓ)).obj ((pointSections ℓ k).obj M)) :
    pointSectionsHom ℓ k (c • g) = (pointUnitEndRingHom ℓ k c).asHom ≫ pointSectionsHom ℓ k g :=
  rfl

/-- The degree-zero graded piece of a module placed in degree zero is its module of global
sections: `Hom_D(𝟙⟦0⟧, M[0]) ≃ Hom(𝟙, M)`. -/
noncomputable def gradedHomZeroSingleEquiv (M : PointMod ℓ k) :
    (ModuleCat.restrictScalars (uliftScalars ℓ)).obj ((pointSections ℓ k).obj M) ≃ₗ[PadicAlgCl ℓ]
      (gradedHom ℓ k 0).obj ((DerivedCategory.singleFunctor (PointMod ℓ k) 0).obj M) where
  toFun g := gradedHomMk ℓ k ((shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).hom.app _ ≫
    (unitSingleIso ℓ k).hom ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
      (pointSectionsHom ℓ k g))
  invFun x := pointSectionsMk ℓ k ((DerivedCategory.singleFunctor (PointMod ℓ k) 0).preimage
    ((unitSingleIso ℓ k).inv ≫ (shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).inv.app _ ≫
      gradedHomHom ℓ k x))
  map_add' g g' := by
    change gradedHomMk ℓ k (_ ≫ _ ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
      (pointSectionsHom ℓ k g + pointSectionsHom ℓ k g')) = _
    rw [Functor.map_add, Preadditive.comp_add, Preadditive.comp_add]
    rfl
  map_smul' c g := by
    apply (show Function.Injective (gradedHomHom ℓ k (n := 0)
      (Y := (DerivedCategory.singleFunctor (PointMod ℓ k) 0).obj M)) from fun _ _ h ↦ h)
    rw [RingHom.id_apply, gradedHomHom_smul]
    change _ ≫ _ ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
      (pointSectionsHom ℓ k (c • g)) = _ ≫ (_ ≫ _ ≫ _)
    rw [pointSectionsHom_smul, Functor.map_comp, ← pointScalar_comp_unitSingleIso_assoc,
      (shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).hom.naturality_assoc]
    rfl
  left_inv g := by
    change pointSectionsMk ℓ k ((DerivedCategory.singleFunctor (PointMod ℓ k) 0).preimage
      ((unitSingleIso ℓ k).inv ≫ (shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).inv.app _ ≫
        ((shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).hom.app _ ≫
          (unitSingleIso ℓ k).hom ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
            (pointSectionsHom ℓ k g)))) = g
    rw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_assoc, Functor.preimage_map]
    rfl
  right_inv x := by
    change gradedHomMk ℓ k ((shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).hom.app _ ≫
      (unitSingleIso ℓ k).hom ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
        ((DerivedCategory.singleFunctor (PointMod ℓ k) 0).preimage
          ((unitSingleIso ℓ k).inv ≫
            (shiftFunctorZero (DerivedCategory (PointMod ℓ k)) ℤ).inv.app _ ≫
              gradedHomHom ℓ k x))) = x
    rw [Functor.map_preimage, Iso.hom_inv_id_assoc, Iso.hom_inv_id_app_assoc]
    rfl

/-- The degree-zero graded piece of a module placed in degree zero is its module of global
sections, naturally in the module. -/
noncomputable def gradedHomZeroSingleIso :
    DerivedCategory.singleFunctor (PointMod ℓ k) 0 ⋙ gradedHom ℓ k 0 ≅
      pointSections ℓ k ⋙ ModuleCat.restrictScalars (uliftScalars ℓ) :=
  (NatIso.ofComponents (fun M ↦ (gradedHomZeroSingleEquiv ℓ k M).toModuleIso) (by
    intro M N f
    ext g
    change gradedHomMk ℓ k (_ ≫ _ ≫ (DerivedCategory.singleFunctor (PointMod ℓ k) 0).map
      (pointSectionsHom ℓ k g ≫ f)) = gradedHomMk ℓ k ((_ ≫ _ ≫ _) ≫ _)
    rw [Functor.map_comp, Category.assoc, Category.assoc])).symm

end GradedZero

end Langlands.Geometry.LambdaAdicRealization
