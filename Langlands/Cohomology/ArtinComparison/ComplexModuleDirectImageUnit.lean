import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageComposition

/-! # The direct-image comparison through the unit of the analytic pullback -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

section Mates

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}

/-- A component of the mate of an isomorphism is invertible when the counit of the first
adjunction and the unit of the second adjunction are invertible at the relevant objects. -/
theorem isIso_mateEquiv_app (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H)
    [IsIso α] (b : B) [IsIso (adj₁.counit.app b)] [IsIso (adj₂.unit.app (G.obj (R₁.obj b)))] :
    IsIso ((mateEquiv adj₁ adj₂ α).app b) := by
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.comp_id]
  infer_instance

end Mates

variable {X Y : Over (Spec (.of ℂ))}

/-- The direct-image comparison is the mate, for the adjunctions between inverse and direct
images of modules, of the conjugate of the square of direct images. -/
theorem complexModuleDirectImageComparison_eq_mateEquiv (f : X ⟶ Y) :
    complexModuleDirectImageComparison f =
      mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f.left)
        (complexModulePullbackPushforwardAdjunction f)
        ((conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction f.left).comp
            (complexModuleAnalytificationAdjunction X))
          ((complexModuleAnalytificationAdjunction Y).comp
            (complexModulePullbackPushforwardAdjunction f))).symm
          (complexModuleDirectImageSquareIso f).hom) := by
  apply (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f.left)
    (complexModulePullbackPushforwardAdjunction f)).symm.injective
  rw [Equiv.symm_apply_apply, complexModuleDirectImageComparison_eq_mate,
    iterated_mateEquiv_conjugateEquiv_symm]

/-- A component of the direct-image comparison is invertible when the counit of inverse and
direct image of modules along the scheme morphism is invertible at `F`, and the unit of inverse
and direct image along the map of complex points is invertible at `(f_* F)ᵃⁿ`. -/
theorem isIso_complexModuleDirectImageComparison_app (f : X ⟶ Y) (F : X.left.Modules)
    [IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f.left).counit.app F)]
    [IsIso ((complexModulePullbackPushforwardAdjunction f).unit.app
      ((complexModuleAnalytification Y).obj ((Scheme.Modules.pushforward f.left).obj F)))] :
    IsIso ((complexModuleDirectImageComparison f).app F) := by
  rw [complexModuleDirectImageComparison_eq_mateEquiv]
  exact isIso_mateEquiv_app _ _ _ F

end Langlands.Cohomology.ArtinComparison
