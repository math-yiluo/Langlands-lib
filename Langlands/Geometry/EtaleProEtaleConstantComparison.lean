import Langlands.Geometry.EtaleProEtaleCohomologyComparison

/-! # Constant coefficients: from `Ext` on the étale site to cohomology of `C(-, A)`

For an `R`-module `M`, an additive identification `ε : M ≃+ A` with a discrete topological group
`A` and a scheme `Y`, the exact functor `P = proEtaleFunctor R Y` (universe lift, forgetting the
module structure, `ν^*`) sends the constant étale sheaf `M_Y` to the pro-étale sheaf `C(-, A)` of
continuous maps (`proEtaleContinuousIso`). The class of `1` is sent to the constant morphisms of the
elements of `M` (`proEtaleUnit_comp_proEtaleConstantIso`), and the identification commutes with
pullback along isomorphisms of schemes (`proEtaleFunctorLowerStar_comp_proEtaleContinuousIso`).

Consequently `Extᵠ(R_Y, M_Y) ⟶ Hᵠ(Y_proét, C(-, A))` (`extToContinuousH`) is bijective for
quasi-compact quasi-separated `Y` (`bijective_extToContinuousH`) and carries the pullback of `Ext`
classes along an isomorphism `e : Y' ≅ Y` to weil-conjectures' `continuousSheafHPullback`
(`extToContinuousH_pullback`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.EtaleProEtaleConstantComparison

set_option autoImplicit false

section ConstantCommute

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {D B : Type*} [Category* D]
  [Category* B] [HasWeakSheafify J D] [HasWeakSheafify J B] (U : D ⥤ B)
  [J.PreservesSheafification U] [J.HasSheafCompose U]

omit [HasWeakSheafify J B] [J.PreservesSheafification U] [J.HasSheafCompose U] in
/-- The unit of the constant-sheaf adjunction at a terminal object `T` is the sheafification map
of the constant presheaf at `T`. -/
lemma constantSheafAdj_unit_app_toSheafify {T : C} (hT : IsTerminal T) (X : D) :
    (constantSheafAdj J D hT).unit.app X =
      (toSheafify J ((Functor.const Cᵒᵖ).obj X)).app (op T) := by
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
  rw [Category.id_comp]
  rfl

/-- The unit of the constant-sheaf adjunction is compatible with `constantCommuteCompose`: the
section `U(η_X)` of `U ∘ c(X)` at a terminal object is sent to the section `η_{U X}` of
`c(U X)`. -/
lemma constantCommuteCompose_unit {T : C} (hT : IsTerminal T) (X : D) :
    U.map ((constantSheafAdj J D hT).unit.app X) ≫
        ((constantCommuteCompose J U).hom.app X).hom.app (op T) =
      (constantSheafAdj J B hT).unit.app (U.obj X) := by
  have h1 := congrArg (fun φ => φ.app (op T))
    (sheafComposeIso_inv_fac J U ((Functor.const Cᵒᵖ).obj X))
  have h2 := congrArg (fun φ => φ.app (op T))
    (toSheafify_naturality J (Functor.constComp Cᵒᵖ X U).hom)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h1 h2
  rw [constantSheafAdj_unit_app_toSheafify, constantSheafAdj_unit_app_toSheafify,
    constantCommuteCompose_hom_app_hom, NatTrans.comp_app]
  exact ((reassoc_of% h1) _).trans (h2.symm.trans (Category.id_comp _))

end ConstantCommute

/-- The value at a terminal object of the constant morphism `ℤ ⟶ G` attached to `x : G` is the
constant section `x`. -/
lemma constantHomEquiv_map_uliftZMultiples {C : Type*} [Category* C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u + 1}] {T : C}
    (hT : IsTerminal T) {G : AddCommGrpCat.{u + 1}} (x : G) :
    Sheaf.constantHomEquiv hT _ ((constantSheaf J AddCommGrpCat.{u + 1}).map
        ((AddCommGrpCat.uliftZMultiplesAddEquiv G).symm x)) =
      (constantSheafAdj J AddCommGrpCat.{u + 1} hT).unit.app G x := by
  have h := (constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv_naturality_left
    ((AddCommGrpCat.uliftZMultiplesAddEquiv G).symm x) (𝟙 _)
  rw [Category.comp_id, Adjunction.homEquiv_id] at h
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
    (((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ _) _) = _
  rw [h]
  exact congrArg (fun y => (constantSheafAdj J AddCommGrpCat.{u + 1} hT).unit.app G y)
    ((AddCommGrpCat.uliftZMultiplesAddEquiv G).apply_symm_apply x)

/-- `uliftZMultiplesAddEquiv` (the value at `1` of a morphism out of `ULift ℤ`) is natural. -/
lemma uliftZMultiplesAddEquiv_comp {G H : AddCommGrpCat.{u + 1}}
    (f : AddCommGrpCat.of (ULift ℤ) ⟶ G) (g : G ⟶ H) :
    AddCommGrpCat.uliftZMultiplesAddEquiv H (f ≫ g) =
      g (AddCommGrpCat.uliftZMultiplesAddEquiv G f) :=
  rfl

/-- **Morphisms out of a constant sheaf of abelian groups** agreeing after every constant morphism
`ℤ ⟶ G`, `1 ↦ x`, are equal: both are determined by their values on global sections. -/
lemma constantSheaf_hom_ext {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u + 1}] {T : C} (hT : IsTerminal T) {G : AddCommGrpCat.{u + 1}}
    {F : Sheaf J AddCommGrpCat.{u + 1}} {f g : (constantSheaf J AddCommGrpCat.{u + 1}).obj G ⟶ F}
    (h : ∀ x : G, (constantSheaf J AddCommGrpCat.{u + 1}).map
        ((AddCommGrpCat.uliftZMultiplesAddEquiv G).symm x) ≫ f =
      (constantSheaf J AddCommGrpCat.{u + 1}).map
        ((AddCommGrpCat.uliftZMultiplesAddEquiv G).symm x) ≫ g) : f = g := by
  apply ((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ _).injective
  ext x
  have hx := congrArg (fun φ => AddCommGrpCat.uliftZMultiplesAddEquiv _
    ((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ _ φ)) (h x)
  simp only [Adjunction.homEquiv_naturality_left, uliftZMultiplesAddEquiv_comp,
    AddEquiv.apply_symm_apply] at hx
  exact hx

open _root_.AlgebraicGeometry AlgebraicGeometry.ProEtale
open EtaleCoefficientUniverseLift EtaleProEtaleCohomologyComparison EtaleConstantUnitPullback
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf sheafLiftUnitSheafIso
  coefficientLiftSelfIso)

variable (R : Type u) [CommRing R] (Y : Scheme.{u})

/-- The forgetful functor from `LiftRing R`-modules to abelian groups preserves sheafification
on the small étale site: it is a left adjoint (to coinduction). -/
instance forget₂PreservesSheafification :
    Y.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}) :=
  Sheaf.preservesSheafification_of_adjunction _ (ModuleCat.forget₂CoinduceAdj (LiftRing R))

/-- `P ∘ c_R ≅ c^{proét} ∘ forget₂ ∘ lift`: the exact functor `proEtaleFunctor` sends constant
sheaves to constant sheaves. -/
def constantSheafCompProEtaleFunctorIso :
    constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R) ⋙ proEtaleFunctor R Y ≅
      (coefficientLift R ⋙ forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}) ⋙
        constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (constantCommuteCompose Y.smallEtaleTopology (coefficientLift R)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (constantCommuteCompose Y.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (comparisonUpperStarConstantSheafIsoAddCommGrpCat Y)) ≪≫
    (Functor.associator _ _ _).symm

/-- The morphism `ℤ ⟶ ULift R` of abelian groups sending `1` to `1`. -/
def intToLift : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶
    (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}).obj
      ((coefficientLift R).obj (ModuleCat.of R R)) :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : LiftRing R)

/-- **The étale class of `1` is constant.** The class `ℤ ⟶ forget((R_Y)↑)` of the section `1`,
read through the identifications of the constant sheaves, is the constant morphism attached to
`ℤ ⟶ ULift R`, `1 ↦ 1`. -/
theorem etaleUnit_comp_constantCommuteCompose :
    etaleUnit R Y ≫ (Etale.sheafForget₂ (LiftRing R) Y).map
        ((constantCommuteCompose Y.smallEtaleTopology (coefficientLift R)).hom.app
          (ModuleCat.of R R)) ≫
      (constantCommuteCompose Y.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})).hom.app
          ((coefficientLift R).obj (ModuleCat.of R R)) =
    (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map (intToLift R) := by
  apply (Sheaf.constantHomEquiv (Etale.terminalEtaleIsTerminal Y) _).injective
  rw [Sheaf.constantHomEquiv_comp, constantHomEquiv_etaleUnit, intToLift]
  erw [constantHomEquiv_map_uliftZMultiples]
  have h1 := constantCommuteCompose_unit Y.smallEtaleTopology (coefficientLift R)
    (Etale.terminalEtaleIsTerminal Y) (ModuleCat.of R R)
  have h2 := constantCommuteCompose_unit Y.smallEtaleTopology
    (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})
    (Etale.terminalEtaleIsTerminal Y) ((coefficientLift R).obj (ModuleCat.of R R))
  rw [← h2, ← h1]
  rfl

/-- The component of `constantSheafCompProEtaleFunctorIso` at `M`: `ν^*` of the two
`constantCommuteCompose` isomorphisms, followed by `ν^* ∘ c ≅ c^{proét}`. -/
lemma constantSheafCompProEtaleFunctorIso_hom_app (M : ModuleCat.{u} R) :
    (constantSheafCompProEtaleFunctorIso R Y).hom.app M =
      (comparisonUpperStar AddCommGrpCat.{u + 1} Y).map
        ((Etale.sheafForget₂ (LiftRing R) Y).map
            ((constantCommuteCompose Y.smallEtaleTopology (coefficientLift R)).hom.app M) ≫
          (constantCommuteCompose Y.smallEtaleTopology
            (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1})).hom.app
              ((coefficientLift R).obj M)) ≫
        (comparisonUpperStarConstantSheafIsoAddCommGrpCat Y).hom.app
          ((forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}).obj
            ((coefficientLift R).obj M)) := by
  simp only [constantSheafCompProEtaleFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc, Functor.comp_map]

/-- **The pro-étale class of `1` is constant.** Through `constantSheafCompProEtaleFunctorIso`, the
class `ℤ ⟶ P(R_Y)` of the section `1` is the constant morphism attached to `ℤ ⟶ ULift R`,
`1 ↦ 1`. -/
theorem proEtaleUnit_comp_constantSheafCompProEtaleFunctorIso :
    proEtaleUnit R Y ≫ (constantSheafCompProEtaleFunctorIso R Y).hom.app (ModuleCat.of R R) =
      (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map (intToLift R) := by
  have hu : proEtaleUnit R Y = (constantIntIsoComparisonUpperStar Y).hom ≫
      (comparisonUpperStar AddCommGrpCat.{u + 1} Y).map (etaleUnit R Y) := rfl
  have hn := (comparisonUpperStarConstantSheafIsoAddCommGrpCat Y).hom.naturality (intToLift R)
  simp only [Functor.comp_map] at hn
  rw [hu, constantSheafCompProEtaleFunctorIso_hom_app, Category.assoc, ← Functor.map_comp_assoc,
    etaleUnit_comp_constantCommuteCompose, hn]
  exact Iso.inv_hom_id_app_assoc (comparisonUpperStarConstantSheafIsoAddCommGrpCat Y) _ _

section Constant

variable {R} (M : ModuleCat.{u} R) {A : Type} [AddCommGroup A] (ε : M ≃+ A)

/-- The identification `ULift M ≅ ULift A` of abelian groups attached to `ε : M ≃+ A`. -/
def liftForgetIso :
    (forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}).obj
        ((coefficientLift R).obj M) ≅ AddCommGrpCat.of (ULift.{u + 1} A) :=
  AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans (ε.trans AddEquiv.ulift.symm))

/-- The morphism `R_Y ⟶ M_Y` of constant étale sheaves attached to `m : M`. -/
abbrev constantPoint (m : M) :
    unitSheaf Y R ⟶ (constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M :=
  (constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).map
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))

variable (A) in
/-- The morphism `ℤ ⟶ ULift A`, `1 ↦ a`. -/
abbrev intMultiples (a : A) :
    AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ AddCommGrpCat.of (ULift.{u + 1} A) :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (ULift.up a)

/-- **The pro-étale sheaf of a constant sheaf is constant.** `P(M_Y) ≅ A` for the constant étale
sheaf `M_Y` of the Library and an additive identification `ε : M ≃+ A`. -/
def proEtaleConstantIso :
    (proEtaleFunctor R Y).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≅
      (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} A)) :=
  (constantSheafCompProEtaleFunctorIso R Y).app M ≪≫
    (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).mapIso (liftForgetIso M ε)

/-- The class of `m : M`, `ℤ ⟶ P(R_Y) ⟶ P(M_Y)`, read through `proEtaleConstantIso`, is the
constant morphism attached to `ε m`. -/
theorem proEtaleUnit_comp_proEtaleConstantIso (m : M) :
    proEtaleUnit R Y ≫ (proEtaleFunctor R Y).map (constantPoint Y M m) ≫
        (proEtaleConstantIso Y M ε).hom =
      (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map
        (intMultiples.{u} A (ε m)) := by
  have hn : (proEtaleFunctor R Y).map (constantPoint Y M m) ≫
      (constantSheafCompProEtaleFunctorIso R Y).hom.app M =
        (constantSheafCompProEtaleFunctorIso R Y).hom.app (ModuleCat.of R R) ≫
          (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map
            ((forget₂ (ModuleCat.{u + 1} (LiftRing R)) AddCommGrpCat.{u + 1}).map
              ((coefficientLift R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)))) :=
    (constantSheafCompProEtaleFunctorIso R Y).hom.naturality _
  rw [proEtaleConstantIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  slice_lhs 2 3 => rw [hn]
  slice_lhs 1 2 => rw [proEtaleUnit_comp_constantSheafCompProEtaleFunctorIso R Y]
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  rw [uliftZMultiplesAddEquiv_comp, intToLift, AddEquiv.apply_symm_apply]
  erw [AddEquiv.apply_symm_apply]
  show ULift.up (ε ((1 : R) • m)) = _
  rw [one_smul]

/-- `proEtaleUnit_comp_proEtaleConstantIso`, read through the inverse of `proEtaleConstantIso`. -/
lemma constantSheafMap_comp_proEtaleConstantIso_inv (m : M) :
    (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map
        (intMultiples.{u} A (ε m)) ≫ (proEtaleConstantIso Y M ε).inv =
      proEtaleUnit R Y ≫ (proEtaleFunctor R Y).map (constantPoint Y M m) := by
  rw [Iso.comp_inv_eq, Category.assoc, proEtaleUnit_comp_proEtaleConstantIso]

section Continuous

variable [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]

variable (A) in
/-- `n ↦ n • a` as a continuous homomorphism `ℤ → A` of discrete groups. -/
def intMultiplesCont (a : A) : ContinuousAddMonoidHom ℤ A :=
  { zmultiplesHom A a with continuous_toFun := continuous_of_discreteTopology }

/-- `constantSheafIsoContinuousSheaf` is natural for the morphisms `ℤ ⟶ A`, `1 ↦ a`. -/
theorem constantSheafMap_intMultiples_comp (a : A) :
    (constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map
        (intMultiples.{u} A a) ≫ (constantSheafIsoContinuousSheaf Y A).hom =
      (constantSheafIsoContinuousSheaf Y ℤ).hom ≫ continuousSheafMap Y (intMultiplesCont A a) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (continuousSheaf Y A).property
  have h1 := toSheafify_constantSheafToContinuousSheaf Y A
  have h2 := toSheafify_constantSheafToContinuousSheaf Y ℤ
  have h3 := toSheafify_naturality (Scheme.ProEt.topology Y)
    ((Functor.const (Y.ProEt)ᵒᵖ).map (intMultiples.{u} A a))
  change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const (Y.ProEt)ᵒᵖ).map (intMultiples.{u} A a)) ≫
      (constantSheafToContinuousSheaf Y A).hom =
    toSheafify _ _ ≫ (constantSheafToContinuousSheaf Y ℤ).hom ≫
      (continuousSheafMap Y (intMultiplesCont A a)).hom
  erw [← reassoc_of% h3, h1]
  have h2' : toSheafify _ _ ≫ (constantSheafToContinuousSheaf Y ℤ).hom ≫
      (continuousSheafMap Y (intMultiplesCont A a)).hom =
        constToContinuousSheaf Y ℤ ≫ (continuousSheafMap Y (intMultiplesCont A a)).hom :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (continuousSheafMap Y (intMultiplesCont A a)).hom) h2)
  refine Eq.trans ?_ h2'.symm
  ext U x
  rfl

variable {Y' : Scheme.{u}} (e : Y' ≅ Y)

/-- The constant morphisms `ℤ ⟶ C(-, A)` of the section `a` are compatible with the pullback
along an isomorphism `e`. -/
theorem constantIntIsoLowerStar_comp_intMultiples (a : A) :
    (constantIntIsoLowerStar e).hom ≫ (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map
        ((constantSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map
          (intMultiples.{u} A a) ≫ (constantSheafIsoContinuousSheaf Y A).hom) =
      (constantSheaf (Scheme.ProEt.topology Y') AddCommGrpCat.{u + 1}).map
          (intMultiples.{u} A a) ≫ (constantSheafIsoContinuousSheaf Y' A).hom ≫
        (continuousSheafIsoLowerStar e A).hom := by
  rw [constantSheafMap_intMultiples_comp, reassoc_of% (constantSheafMap_intMultiples_comp Y' a),
    constantIntIsoLowerStar, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  congr 1

/-- **The pro-étale sheaf of a constant sheaf is `C(-, A)`.** `P(M_Y) ≅ C(-, A)` for the constant
étale sheaf `M_Y` and an additive identification `ε : M ≃+ A` with a discrete group `A`. -/
def proEtaleContinuousIso :
    (proEtaleFunctor R Y).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≅
      continuousSheaf Y A :=
  proEtaleConstantIso Y M ε ≪≫ constantSheafIsoContinuousSheaf Y A

/-- **`proEtaleContinuousIso` commutes with pullback along an isomorphism.** Let `e : Y' ≅ Y` and
`ψ : e^* M_Y ⟶ M_{Y'}` be compatible with the constant morphisms of the elements of `M`
(`α ∘ e^*(m) ∘ ψ = m` for the pullback `α : R_{Y'} ⟶ e^* R_Y` of the section `1`). Then the
comparison `proEtaleFunctorLowerStar` followed by `P(ψ)` is, through `proEtaleContinuousIso`, the
identification `(e⁻¹)_* C(-, A) ≅ C(-, A)`. -/
theorem proEtaleFunctorLowerStar_comp_proEtaleContinuousIso
    (ψ : (EtaleInverseImage.inverseImage e.hom R).obj
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ⟶
      (constantSheaf Y'.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    (hψ : ∀ m : M, EtaleCohomologyExt.unitPullback e.hom R ≫
      (EtaleInverseImage.inverseImage e.hom R).map (constantPoint Y M m) ≫ ψ =
        constantPoint Y' M m) :
    (proEtaleFunctorLowerStar R Y e).app
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≫
        (proEtaleFunctor R Y').map ψ ≫ (proEtaleContinuousIso Y' M ε).hom =
      (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map (proEtaleContinuousIso Y M ε).hom ≫
        (continuousSheafIsoLowerStar e A).inv := by
  rw [← cancel_epi ((constantSheafIsoContinuousSheaf Y' A).hom ≫
    (continuousSheafIsoLowerStar e A).hom ≫
      (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map (proEtaleContinuousIso Y M ε).inv)]
  have hR : ((constantSheafIsoContinuousSheaf Y' A).hom ≫
      (continuousSheafIsoLowerStar e A).hom ≫
        (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map (proEtaleContinuousIso Y M ε).inv) ≫
      (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map (proEtaleContinuousIso Y M ε).hom ≫
        (continuousSheafIsoLowerStar e A).inv = (constantSheafIsoContinuousSheaf Y' A).hom := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [hR]
  apply constantSheaf_hom_ext (Scheme.ProEt.topology Y') (Scheme.ProEt.isTerminalMkId Y')
  rintro ⟨a⟩
  obtain ⟨m, rfl⟩ := ε.surjective a
  change (constantSheaf (Scheme.ProEt.topology Y') AddCommGrpCat.{u + 1}).map
      (intMultiples.{u} A (ε m)) ≫ _ =
    (constantSheaf (Scheme.ProEt.topology Y') AddCommGrpCat.{u + 1}).map
      (intMultiples.{u} A (ε m)) ≫ _
  simp only [Category.assoc]
  rw [← reassoc_of% (constantIntIsoLowerStar_comp_intMultiples Y e (ε m)),
    ← Functor.map_comp_assoc]
  simp only [proEtaleContinuousIso, Iso.trans_inv, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [constantSheafMap_comp_proEtaleConstantIso_inv, Functor.map_comp, Category.assoc]
  have hn : (ProEtale.lowerStar AddCommGrpCat.{u + 1} e.inv).map
        ((proEtaleFunctor R Y).map (constantPoint Y M m)) ≫
        (proEtaleFunctorLowerStar R Y e).app
          ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) =
      (proEtaleFunctorLowerStar R Y e).app (unitSheaf Y R) ≫ (proEtaleFunctor R Y').map
        ((EtaleInverseImage.inverseImage e.hom R).map (constantPoint Y M m)) :=
    (proEtaleFunctorLowerStar R Y e).naturality _
  slice_lhs 3 4 => rw [hn]
  slice_lhs 1 3 => rw [proEtaleUnit_pullback R Y e]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hψ m]
  slice_lhs 1 3 => rw [proEtaleUnit_comp_proEtaleConstantIso Y' M ε m]

attribute [local instance high] hasExt_moduleSheaf hasExt_sheafEtaleLift hasExt_sheafEtaleAb
  hasExt_sheafProEtAb

/-- **From `Ext` over `R` to the pro-étale cohomology of `C(-, A)`.**
`Extᵠ(R_Y, M_Y) ⟶ Hᵠ(Y_proét, C(-, A))`: `extToProEtaleH` followed by `proEtaleContinuousIso`. -/
def extToContinuousH (q : ℕ) :
    Abelian.Ext (unitSheaf Y R) ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) q →+
      Sheaf.H (continuousSheaf Y A) q :=
  (Sheaf.H.map (proEtaleContinuousIso Y M ε).hom q).comp (extToProEtaleH R Y _ q)

/-- `extToContinuousH` as a composition of `Ext` classes. -/
lemma extToContinuousH_apply (q : ℕ)
    (x : Abelian.Ext (unitSheaf Y R)
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) q) :
    extToContinuousH Y M ε q x =
      (extToProEtaleH R Y _ q x).comp (Abelian.Ext.mk₀ (proEtaleContinuousIso Y M ε).hom)
        (add_zero q) :=
  rfl

/-- `extToContinuousH` is bijective for quasi-compact quasi-separated schemes. -/
theorem bijective_extToContinuousH [CompactSpace Y] [QuasiSeparatedSpace Y] (q : ℕ) :
    Function.Bijective (extToContinuousH Y M ε q) := by
  rw [extToContinuousH, AddMonoidHom.coe_comp]
  refine Function.Bijective.comp ?_ (bijective_extToProEtaleH R Y _ q)
  refine ⟨fun x y h => ?_, fun y => ⟨Sheaf.H.map (proEtaleContinuousIso Y M ε).inv q y, ?_⟩⟩
  · have h' := congrArg (Sheaf.H.map (proEtaleContinuousIso Y M ε).inv q) h
    simpa only [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply] using h'
  · rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]

/-- **`extToContinuousH` commutes with pullback along an isomorphism.** For `e : Y' ≅ Y` and `ψ` as
in `proEtaleFunctorLowerStar_comp_proEtaleContinuousIso`, the `Ext` pullback `x ↦ α ∘ e^*(x) ∘ ψ`
corresponds to the pullback `continuousSheafHPullback e A q` of pro-étale cohomology. -/
theorem extToContinuousH_pullback
    (ψ : (EtaleInverseImage.inverseImage e.hom R).obj
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ⟶
      (constantSheaf Y'.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    (hψ : ∀ m : M, EtaleCohomologyExt.unitPullback e.hom R ≫
      (EtaleInverseImage.inverseImage e.hom R).map (constantPoint Y M m) ≫ ψ =
        constantPoint Y' M m) (q : ℕ)
    (x : Abelian.Ext (unitSheaf Y R)
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) q) :
    extToContinuousH Y' M ε q
        (((Abelian.Ext.mk₀ (EtaleCohomologyExt.unitPullback e.hom R)).comp
          (x.mapExactFunctor (EtaleInverseImage.inverseImage e.hom R)) (zero_add q)).comp
          (Abelian.Ext.mk₀ ψ) (add_zero q)) =
      continuousSheafHPullback e A q (extToContinuousH Y M ε q x) := by
  have hP : ∀ z : Abelian.Ext (unitSheaf Y' R) ((EtaleInverseImage.inverseImage e.hom R).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M)) q,
      extToProEtaleH R Y' _ q (z.comp (Abelian.Ext.mk₀ ψ) (add_zero q)) =
        (extToProEtaleH R Y' _ q z).comp (Abelian.Ext.mk₀ ((proEtaleFunctor R Y').map ψ))
          (add_zero q) := by
    intro z
    rw [extToProEtaleH, extToProEtaleH, Functor.mapExtComp_apply, Functor.mapExtComp_apply,
      Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
      Abelian.Ext.comp_assoc_of_third_deg_zero]
  rw [extToContinuousH_apply, extToContinuousH_apply, hP, extToProEtaleH_pullback,
    continuousSheafHPullback_apply, Functor.mapExtComp_apply, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀]
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Category.assoc]
  rw [proEtaleFunctorLowerStar_comp_proEtaleContinuousIso Y M ε e ψ hψ]

end Continuous

end Constant

end Langlands.Geometry.EtaleProEtaleConstantComparison
