import Langlands.CategoryTheory.RightDerivedSectionsDetection
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleCoyoneda
import WeilConjectures.Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Cohomology of a right derived functor with the abelian groups of another

Let `E ⊣ H` be an adjunction with `E : ModuleCat R ⥤ A` exact, and let `G : A ⥤ ModuleCat R'` be
an additive functor whose underlying functor to abelian groups is isomorphic to that of `H`.
Then `Hⁿ(RG W) ≅ Hom(E(R)[0], W⟦n⟧)` as abelian groups, naturally in `W`
(`Langlands.CategoryTheory.rightDerivedHomologyForget₂Iso`). So `Hⁿ(RG W)` is finite exactly when
`Hom(E(R)[0], W⟦n⟧)` is, and an endomorphism `φ` of `W` acts trivially on `Hⁿ(RG W)` when
post-composition with `φ⟦n⟧` fixes `Hom(E(R)[0], W⟦n⟧)`.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits Opposite Abelian

universe v u

section Transfer

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{v} A]
  [HasKInjectiveResolutions A]
  {R R' : Type v} [Ring R] [Ring R'] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  [HasDerivedCategory.{v} (ModuleCat.{v} R')] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  {E : ModuleCat.{v} R ⥤ A} (H : A ⥤ ModuleCat.{v} R) (G : A ⥤ ModuleCat.{v} R') [E.Additive]
  [H.Additive] [G.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] (adj : E ⊣ H)
  (e : G ⋙ forget₂ (ModuleCat.{v} R') AddCommGrpCat ≅ H ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat)

/-- Let `E ⊣ H` with `E : ModuleCat R ⥤ A` exact, and `G : A ⥤ ModuleCat R'` additive with the
same underlying functor to abelian groups as `H`. Then the `n`-th cohomology of `RG W`, as an
abelian group, is `Hom(E(R)[0], W⟦n⟧)`, naturally in `W`. -/
def rightDerivedHomologyForget₂Iso (n : ℤ) :
    G.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R') n ⋙
        forget₂ (ModuleCat.{v} R') AddCommGrpCat ≅
      shiftFunctor (DerivedCategory A) n ⋙ preadditiveCoyoneda.obj
        (op ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)))) :=
  Functor.isoWhiskerLeft _
      ((forget₂ (ModuleCat.{v} R') AddCommGrpCat).mapDerivedCategoryHomologyFunctorIso n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (G.rightDerivedFunctorCompMapDerivedCategoryIso
        (forget₂ (ModuleCat.{v} R') AddCommGrpCat)).symm _ ≪≫
    Functor.isoWhiskerRight (Functor.rightDerivedFunctorNatIso e) _ ≪≫
    Functor.isoWhiskerRight
      (H.rightDerivedFunctorCompMapDerivedCategoryIso
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((forget₂ (ModuleCat.{v} R) AddCommGrpCat).mapDerivedCategoryHomologyFunctorIso n).symm ≪≫
    (shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso E H adj n).symm

include adj e in
/-- The `n`-th cohomology of `RG W` is finite exactly when `Hom(E(R)[0], W⟦n⟧)` is. -/
theorem finite_homology_rightDerivedFunctor_obj_iff (n : ℤ) (W : DerivedCategory A) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R') n).obj
        (G.rightDerivedFunctor.obj W)) ↔
      Finite ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)) ⟶ W⟦n⟧) :=
  Equiv.finite_iff
    ((rightDerivedHomologyForget₂Iso H G adj e n).app W).addCommGroupIsoToAddEquiv.toEquiv

include adj e in
/-- If post-composition with `φ⟦n⟧` fixes every morphism `E(R)[0] ⟶ W⟦n⟧`, then `φ` acts
trivially on the `n`-th cohomology of `RG W`. -/
theorem homology_rightDerivedFunctor_map_eq_id (n : ℤ) {W : DerivedCategory A} (φ : W ⟶ W)
    (hφ : ∀ c : (DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)) ⟶ W⟦n⟧,
      c ≫ φ⟦n⟧' = c) :
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R') n).map (G.rightDerivedFunctor.map φ) =
      𝟙 _ := by
  have h := (rightDerivedHomologyForget₂Iso H G adj e n).hom.naturality φ
  have h' : (shiftFunctor (DerivedCategory A) n ⋙ preadditiveCoyoneda.obj
      (op ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R))))).map φ = 𝟙 _ := by
    ext c
    exact hφ c
  rw [h', Category.comp_id] at h
  have h'' := (cancel_mono ((rightDerivedHomologyForget₂Iso H G adj e n).hom.app W)).1
    (h.trans (Category.id_comp _).symm)
  apply (forget₂ (ModuleCat.{v} R') AddCommGrpCat).map_injective
  rw [_root_.CategoryTheory.Functor.map_id]
  exact h''

end Transfer

section Composite

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{v} A]
  [HasKInjectiveResolutions A]
  {R R' : Type v} [Ring R] [Ring R'] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  [HasDerivedCategory.{v} (ModuleCat.{v} R')] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  {E : ModuleCat.{v} R ⥤ A} (H : A ⥤ ModuleCat.{v} R) (G : A ⥤ ModuleCat.{v} R') [E.Additive]
  [H.Additive] [G.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] (adj : E ⊣ H)
  (e : G ⋙ forget₂ (ModuleCat.{v} R') AddCommGrpCat ≅ H ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat)
  {B : Type*} [Category.{v} B] [Abelian B] [HasDerivedCategory.{v} B]
  {Lf : DerivedCategory A ⥤ DerivedCategory B} {Rf : DerivedCategory B ⥤ DerivedCategory A}
  [Lf.Additive] [Rf.CommShift ℤ] (adj' : Lf ⊣ Rf) (P : B) [Projective P]
  (i : (DerivedCategory.singleFunctor B 0).obj P ≅
    Lf.obj ((DerivedCategory.singleFunctor A 0).obj (E.obj (ModuleCat.of R R))))

/-- Let `E ⊣ H` and `G` be as in `rightDerivedHomologyForget₂Iso`, let `Lf ⊣ Rf` be an adjunction
of derived categories with `Rf` compatible with the shifts, and let `P` be a projective object
with `P[0] ≅ Lf(E(R)[0])`. Then the `n`-th cohomology of `RG(Rf W)`, as an abelian group, is
`Hom(P, Hⁿ W)`, naturally in `W`. -/
def rightDerivedHomologyForget₂CompIso (n : ℤ) :
    Rf ⋙ G.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R') n ⋙
        forget₂ (ModuleCat.{v} R') AddCommGrpCat ≅
      DerivedCategory.homologyFunctor B n ⋙ preadditiveCoyoneda.obj (op P) :=
  Functor.isoWhiskerLeft Rf (rightDerivedHomologyForget₂Iso H G adj e n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Rf.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (adj'.preadditiveCoyonedaObjIso _).symm ≪≫
    Functor.isoWhiskerLeft _ (preadditiveCoyoneda.mapIso i.op) ≪≫
    DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso P n

include adj e adj' i in
/-- The `n`-th cohomology of `RG(Rf W)` is finite exactly when `Hom(P, Hⁿ W)` is. -/
theorem finite_homology_rightDerivedFunctor_obj_comp_iff (n : ℤ) (W : DerivedCategory B) :
    Finite ((DerivedCategory.homologyFunctor (ModuleCat.{v} R') n).obj
        (G.rightDerivedFunctor.obj (Rf.obj W))) ↔
      Finite (P ⟶ (DerivedCategory.homologyFunctor B n).obj W) :=
  Equiv.finite_iff
    ((rightDerivedHomologyForget₂CompIso H G adj e adj' P i n).app W).addCommGroupIsoToAddEquiv.toEquiv

include adj e adj' i in
/-- An endomorphism `φ` of `W` acting trivially on `Hⁿ W` acts trivially on the `n`-th cohomology
of `RG(Rf W)`. -/
theorem homology_rightDerivedFunctor_map_comp_eq_id (n : ℤ) {W : DerivedCategory B} (φ : W ⟶ W)
    (hφ : (DerivedCategory.homologyFunctor B n).map φ = 𝟙 _) :
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R') n).map
      (G.rightDerivedFunctor.map (Rf.map φ)) = 𝟙 _ := by
  have h := (rightDerivedHomologyForget₂CompIso H G adj e adj' P i n).hom.naturality φ
  have h' : (DerivedCategory.homologyFunctor B n ⋙ preadditiveCoyoneda.obj (op P)).map φ =
      𝟙 _ := by
    ext c
    exact (congrArg (fun g ↦ (show P ⟶ (DerivedCategory.homologyFunctor B n).obj W from c) ≫ g)
      hφ).trans (Category.comp_id _)
  rw [h', Category.comp_id] at h
  have h'' := (cancel_mono ((rightDerivedHomologyForget₂CompIso H G adj e adj' P i n).hom.app
    W)).1 (h.trans (Category.id_comp _).symm)
  apply (forget₂ (ModuleCat.{v} R') AddCommGrpCat).map_injective
  rw [_root_.CategoryTheory.Functor.map_id]
  exact h''

end Composite


section FiniteHom

variable {C : Type*} [Category C]

/-- Morphisms from `X` to a finite biproduct form a finite set when those to each summand do. -/
theorem finite_hom_biproduct [Preadditive C] {ι : Type*} [Finite ι] (X : C) (Y : ι → C)
    [HasBiproduct Y] [∀ i, Finite (X ⟶ Y i)] : Finite (X ⟶ ⨁ Y) :=
  Finite.of_injective (fun c i ↦ c ≫ biproduct.π Y i)
    (fun _ _ h ↦ biproduct.hom_ext _ _ fun i ↦ congrFun h i)

/-- Morphisms from a projective object `P` to a quotient `Z` of `Y` form a finite set when those
to `Y` do. -/
theorem finite_hom_of_epi (P : C) [Projective P] {Y Z : C} (g : Y ⟶ Z) [Epi g]
    [Finite (P ⟶ Y)] : Finite (P ⟶ Z) :=
  Finite.of_surjective (fun c ↦ c ≫ g) fun c ↦ ⟨Projective.factorThru c g, by simp⟩

end FiniteHom

end Langlands.CategoryTheory

