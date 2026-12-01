import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianStatement
import WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology
import WeilConjectures.CategoryTheory.Sites.InjectivePresheafModuleNerveAcyclic
import WeilConjectures.CategoryTheory.Sites.PresheafCechVanishingCriterion
import WeilConjectures.AlgebraicGeometry.EtaleULiftHomology
import WeilConjectures.AlgebraicGeometry.EtaleULiftInjectiveResolution
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Module and abelian étale cohomology agree

This file proves `Langlands.Cohomology.EtaleModuleAbelianCohomologyStatement`, the case of
The Stacks Project, Cohomology on Sites, Lemma 21.12.4 (Tag 03FD) for the small étale site
of a scheme and a constant coefficient ring `R`, with the underlying abelian sheaf lifted to
`AddCommGrpCat.{u + 1}`.

As in the proof of Tag 03FD, the key input is that the underlying abelian sheaf of an injective
sheaf of `R`-modules has no higher cohomology: its underlying presheaf of modules is injective,
so its presheaf Čech complexes are acyclic. The comparison of derived functors then uses the
derived functors of a composite `F ⋙ G` with `F` exact and sending injectives to `G`-acyclic
objects, in place of universal δ-functors.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.Geometry

universe w v u

set_option autoImplicit false

namespace Langlands.Cohomology

namespace ConstantRingPresheafModules

variable {C : Type w} [Category.{v} C] (R : Type v) [CommRing R]

/-- The constant presheaf of rings with value `R`. -/
abbrev ring : Cᵒᵖ ⥤ RingCat.{v} := (Functor.const Cᵒᵖ).obj (RingCat.of R)

set_option backward.isDefEq.respectTransparency false in
/-- A presheaf of `R`-modules, viewed as a presheaf of modules over the constant presheaf of
rings. -/
def toPresheafOfModulesObj (P : Cᵒᵖ ⥤ ModuleCat.{v} R) :
    PresheafOfModules.{v} (ring (C := C) R) :=
  letI (X : Cᵒᵖ) : Module ((ring (C := C) R).obj X)
      ((P ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj X) := (P.obj X).isModule
  PresheafOfModules.ofPresheaf (P ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    (fun {_ _} f r m ↦ (P.map f).hom.map_smul r m)

set_option backward.isDefEq.respectTransparency false in
/-- Presheaves of `R`-modules as presheaves of modules over the constant presheaf of rings. -/
def toPresheafOfModules : (Cᵒᵖ ⥤ ModuleCat.{v} R) ⥤ PresheafOfModules.{v} (ring (C := C) R) where
  obj P := toPresheafOfModulesObj R P
  map {P Q} φ := PresheafOfModules.homMk
      (M₁ := toPresheafOfModulesObj R P) (M₂ := toPresheafOfModulesObj R Q)
      (Functor.whiskerRight φ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
      (fun X r m ↦ (φ.app X).hom.map_smul r m)
  map_id P := by ext X x; rfl
  map_comp φ ψ := by ext X x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- A presheaf of modules over the constant presheaf of rings, as a presheaf of `R`-modules. -/
def ofPresheafOfModulesObj (M : PresheafOfModules.{v} (ring (C := C) R)) :
    Cᵒᵖ ⥤ ModuleCat.{v} R where
  obj X := letI : Module R (M.obj X) := (M.obj X).isModule; ModuleCat.of R (M.obj X)
  map {X Y} f :=
    letI : Module R (M.obj X) := (M.obj X).isModule
    letI : Module R (M.obj Y) := (M.obj Y).isModule
    ModuleCat.ofHom
    { toFun := fun x ↦ M.map f x
      map_add' := fun x y ↦ map_add (M.map f).hom x y
      map_smul' := fun r m ↦ M.map_smul f r m }
  map_id X := by
    ext x
    exact congr($(M.presheaf.map_id X) x)
  map_comp f g := by
    ext x
    exact M.map_comp_apply f g x

set_option backward.isDefEq.respectTransparency false in
/-- Presheaves of modules over the constant presheaf of rings as presheaves of `R`-modules. -/
def ofPresheafOfModules :
    PresheafOfModules.{v} (ring (C := C) R) ⥤ (Cᵒᵖ ⥤ ModuleCat.{v} R) where
  obj M := ofPresheafOfModulesObj R M
  map {M N} φ :=
    { app X :=
        letI : Module R (M.obj X) := (M.obj X).isModule
        letI : Module R (N.obj X) := (N.obj X).isModule
        ModuleCat.ofHom (φ.app X).hom
      naturality {X Y} f := by
        ext x
        exact PresheafOfModules.naturality_apply φ f x }
  map_id M := by ext X x; rfl
  map_comp φ ψ := by ext X x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Presheaves of `R`-modules are presheaves of modules over the constant presheaf of rings. -/
def equivalence : (Cᵒᵖ ⥤ ModuleCat.{v} R) ≌ PresheafOfModules.{v} (ring (C := C) R) :=
  CategoryTheory.Equivalence.mk (toPresheafOfModules R) (ofPresheafOfModules R)
    (NatIso.ofComponents
      (fun P ↦ NatIso.ofComponents (fun X ↦ Iso.refl _) (by intros; ext; rfl))
      (by intros; ext; rfl))
    (NatIso.ofComponents
      (fun M ↦ PresheafOfModules.isoMk (fun X ↦ Iso.refl _) (by intros; ext; rfl))
      (by intros; ext; rfl))

/-- An injective presheaf of `R`-modules stays injective as a presheaf of modules over the
constant presheaf of rings. -/
theorem injective_toPresheafOfModules_obj (P : Cᵒᵖ ⥤ ModuleCat.{v} R) [Injective P] :
    Injective ((toPresheafOfModules R).obj P) :=
  ((equivalence R).map_injective_iff P).2 inferInstance

end ConstantRingPresheafModules

namespace EtaleModuleAbelian

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Underlying abelian group of an `R`-module, lifted to the universe of the étale site. -/
abbrev liftForget : ModuleCat.{u} R ⥤ AddCommGrpCat.{u + 1} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Lifting the underlying abelian groups preserves étale sheaves: the forgetful functor of
modules is a right adjoint, and the forgetful functor of `AddCommGrpCat.{u + 1}` reflects the
limits of the sheaf condition. -/
instance liftForget_hasSheafCompose :
    X.smallEtaleTopology.HasSheafCompose (liftForget R) := by
  let F := liftForget R
  let G := forget AddCommGrpCat.{u + 1}
  have : PreservesLimitsOfSize.{u, u + 1} (forget (ModuleCat.{u} R)) :=
    (ModuleCat.adj R).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{u, u + 1} (F ⋙ G) := by
    change PreservesLimitsOfSize.{u, u + 1} (forget (ModuleCat.{u} R) ⋙
      CategoryTheory.uliftFunctor.{u + 1, u})
    infer_instance
  have : ReflectsLimitsOfSize.{u + 1, u + 1} G :=
    reflectsLimits_of_reflectsIsomorphisms (G := G)
  have : ReflectsLimitsOfSize.{u, u + 1} G :=
    reflectsLimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} G
  have : PreservesLimitsOfSize.{u, u + 1} F :=
    preservesLimits_of_reflects_of_preserves F G
  exact hasSheafCompose_of_preservesLimitsOfSize _ (F := F)

/-- The underlying abelian presheaf of an étale sheaf of modules is a sheaf: after the
universe lift it is one, and the lift is fully faithful. -/
instance forget₂_hasSheafCompose :
    X.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) where
  isSheaf P hP := Presheaf.isSheaf_of_isSheaf_comp _ _ AddCommGrpCat.uliftFunctor.{u + 1, u}
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := liftForget R) P hP)

/-- The underlying abelian sheaf of an étale sheaf of `R`-modules. -/
abbrev sheafForget₂ :
    EtaleDerivedSections.ModuleSheaf X R ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

instance : (sheafForget₂ X R).Additive where
  map_add {_ _ _ _} := by
    apply Sheaf.hom_ext
    ext U x
    rfl

instance : PreservesFiniteLimits (sheafForget₂ X R) := by
  have : PreservesFiniteLimits (sheafForget₂ X R ⋙ sheafToPresheaf _ AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙
      (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

instance : PreservesFiniteColimits (sheafForget₂ X R) := by
  have hadj := ModuleCat.forget₂CoinduceAdj.{u} R
  have : PreservesLimitsOfSize.{u, u + 1} (ModuleCat.coinduce.{u} R) :=
    hadj.rightAdjoint_preservesLimits
  have : X.smallEtaleTopology.HasSheafCompose (ModuleCat.coinduce.{u} R) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  have := (Sheaf.adjunction X.smallEtaleTopology hadj).isLeftAdjoint
  exact preservesFiniteColimits_of_natIso
    (sheafToPresheafCompWhiskeringRightCompPresheafToSheafIso _ _)

/-- Lifting abelian étale sheaves to the universe of the site. -/
abbrev sheafULift :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}

instance : (sheafULift X).Additive := { map_add := fun {_ _ _ _} ↦ rfl }

instance : (sheafULift X).PreservesHomology := Scheme.etale_ulift_preservesHomology X

instance : PreservesFiniteLimits (sheafULift X) :=
  (sheafULift X).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (sheafULift X) :=
  (sheafULift X).preservesFiniteColimits_of_preservesHomology

/-- The underlying abelian sheaf of an étale sheaf of `R`-modules, lifted to the universe of
the site. Its presheaf is `T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor`. -/
abbrev liftSheaf :
    EtaleDerivedSections.ModuleSheaf X R ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  sheafForget₂ X R ⋙ sheafULift X

/-- Evaluation of abelian étale sheaves at the terminal object of the site. -/
abbrev terminalEvaluation (A : Type w) [Category.{v} A] :
    Sheaf X.smallEtaleTopology A ⥤ A :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (evaluation X.Etaleᵒᵖ A).obj (op (⊤_ X.Etale))

/-- The free abelian presheaf on the terminal object is the constant presheaf `ℤ`. -/
def freeYonedaTerminalIso :
    yoneda.obj (⊤_ X.Etale) ⋙ AddCommGrpCat.free ≅
      (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  NatIso.ofComponents (fun U ↦ by
      letI : Unique (U.unop ⟶ ⊤_ X.Etale) := uniqueToTerminal U.unop
      exact ((FreeAbelianGroup.uniqueEquiv _).trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro a
      have key (T : Type u) [Unique T] (t : T) :
          ((FreeAbelianGroup.uniqueEquiv T).trans AddEquiv.ulift.symm) (FreeAbelianGroup.of t) =
            (ULift.up 1 : ULift.{u} ℤ) :=
        congrArg ULift.up (FreeAbelianGroup.lift_apply_of (fun _ : T ↦ (1 : ℤ)) t)
      exact (@key (V.unop ⟶ ⊤_ X.Etale) (uniqueToTerminal V.unop) _).trans
        (@key (U.unop ⟶ ⊤_ X.Etale) (uniqueToTerminal U.unop) _).symm)

/-- On the terminal object, cohomology of the representable agrees with `Sheaf.H`. -/
def cohomologyTerminalEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Sheaf.H'.{u} F q (⊤_ X.Etale) ≃+ Sheaf.H.{u} F q :=
  (Abelian.Ext.precompAddEquiv
    ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      (freeYonedaTerminalIso X)) F q).symm

/-- The underlying abelian sheaf of an injective étale sheaf of `R`-modules has no higher
right derived functors of evaluation at the terminal object, computed in `AddCommGrpCat.{u}`.
The presheaf Čech complexes vanish because the underlying presheaf of modules is injective. -/
theorem isZero_rightDerived_terminalEvaluation_forget₂
    (I : EtaleDerivedSections.ModuleSheaf X R) [Injective I] (n : ℕ) :
    IsZero (((terminalEvaluation X AddCommGrpCat.{u}).rightDerived (n + 1)).obj
      ((sheafForget₂ X R).obj I)) := by
  have hI : Injective I.obj := (sheafificationAdjunction _ _).map_injective I inferInstance
  have hM := ConstantRingPresheafModules.injective_toPresheafOfModules_obj R I.obj
  have hcech (f : Arrow (X.Etaleᵒᵖ ⥤ Type u)) (q : ℕ) (hq : 0 < q) :
      IsZero ((presheafCechComplex f ((sheafForget₂ X R).obj I).obj).homology q) :=
    injective_presheaf_module_nerve_acyclic _
      ((ConstantRingPresheafModules.toPresheafOfModules R).obj I.obj) f q hq
  have hH' : IsZero (Sheaf.H'.{u} ((sheafForget₂ X R).obj I) (n + 1) (⊤_ X.Etale)) :=
    Sheaf.isZero_H'_of_presheafCech_vanishing _ hcech _ (n + 1) n.succ_pos
  obtain ⟨e⟩ := Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation_succ
    X.smallEtaleTopology (⊤_ X.Etale) terminalIsTerminal ((sheafForget₂ X R).obj I) n
  have : Subsingleton (Sheaf.H'.{u} ((sheafForget₂ X R).obj I) (n + 1) (⊤_ X.Etale)) :=
    AddCommGrpCat.subsingleton_of_isZero hH'
  have : Subsingleton (((terminalEvaluation X AddCommGrpCat.{u}).rightDerived (n + 1)).obj
      ((sheafForget₂ X R).obj I)) :=
    ((cohomologyTerminalEquiv X _ (n + 1)).trans e).symm.toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The lifted underlying abelian sheaf of an injective étale sheaf of `R`-modules is acyclic
for evaluation at the terminal object. -/
theorem rightAcyclic_liftSheaf_obj (I : EtaleDerivedSections.ModuleSheaf X R) [Injective I] :
    (terminalEvaluation X AddCommGrpCat.{u + 1}).rightAcyclic ((liftSheaf X R).obj I) := by
  intro n
  let F := (sheafForget₂ X R).obj I
  let Rs := injectiveResolution F
  obtain ⟨S, hS⟩ := Scheme.exists_etale_ulift_injectiveResolution X F Rs
  obtain ⟨e⟩ := hS (⊤_ X.Etale)
  have h0 := isZero_rightDerived_terminalEvaluation_forget₂ X R I n
  refine IsZero.of_iso ?_ (S.isoRightDerivedObj (terminalEvaluation X AddCommGrpCat.{u + 1})
    (n + 1))
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso e)
  refine IsZero.of_iso ?_ (((((terminalEvaluation X AddCommGrpCat.{u}).mapHomologicalComplex
    _).obj Rs.cocomplex).sc (n + 1)).mapHomologyIso AddCommGrpCat.uliftFunctor.{u + 1, u})
  exact Functor.map_isZero _
    (h0.of_iso (Rs.isoRightDerivedObj (terminalEvaluation X AddCommGrpCat.{u}) (n + 1)).symm)

end EtaleModuleAbelian

open EtaleModuleAbelian in
/-- **Module and abelian étale cohomology agree.** On a quasi-compact quasi-separated scheme,
the derived global sections of an étale sheaf of `R`-modules are, as abelian groups, the
cohomology `Sheaf.H` of any abelian sheaf whose presheaf is the underlying abelian presheaf
lifted to `AddCommGrpCat.{u + 1}`. -/
theorem etaleModuleAbelianCohomology (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (R : Type u) [CommRing R] :
    EtaleModuleAbelianCohomologyStatement X R := by
  intro T G ⟨eG⟩ q
  let Γ' := terminalEvaluation X AddCommGrpCat.{u + 1}
  have hcomp : EtaleDerivedSections.sections X R ⋙ liftForget R ≅ liftSheaf X R ⋙ Γ' :=
    Functor.isoWhiskerRight (EtaleDerivedSections.sectionsIso X R) (liftForget R) ≪≫
      Iso.refl _
  let e₁ := (Functor.rightDerivedCompObjIso (EtaleDerivedSections.sections X R)
    (liftForget R) q T).symm
  let e₂ := Functor.rightDerivedObjIsoOfIso hcomp q T
  let e₃ := (Functor.rightDerivedCompIsoOfExactOfRightAcyclic (liftSheaf X R) Γ'
    (fun I _ ↦ rightAcyclic_liftSheaf_obj X R I) q).app T
  let eGs : G ≅ (liftSheaf X R).obj T :=
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).preimageIso eG
  let e₄ := (Γ'.rightDerived q).mapIso eGs.symm
  have h₅ : Nonempty ((Γ'.rightDerived q).obj G ≃+ Sheaf.H G q) := by
    cases q with
    | zero =>
      exact ⟨(Γ'.rightDerivedZeroIsoSelf.app G).addCommGroupIsoToAddEquiv.trans
        (Sheaf.H.equiv₀ G terminalIsTerminal).symm⟩
    | succ n =>
      obtain ⟨e⟩ := Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation_succ
        X.smallEtaleTopology (⊤_ X.Etale) terminalIsTerminal G n
      exact ⟨e.symm⟩
  obtain ⟨e₅⟩ := h₅
  exact ⟨AddEquiv.ulift.symm.trans
    ((e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄).addCommGroupIsoToAddEquiv.trans e₅)⟩

end Langlands.Cohomology
