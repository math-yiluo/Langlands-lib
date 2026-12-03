import Langlands.MathlibBase
import WeilConjectures.CategoryTheory.DerivedCoyonedaEvaluation
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.HomologyZero
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import WeilConjectures.CategoryTheory.Preadditive.CoyonedaSectionsExtendScalars
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The cohomology of derived sections over an object, with its scalars

Let `A` be a Grothendieck abelian category, `P` an object of `A` and `c : R →+* (End P)ᵐᵒᵖ` an
action of a commutative ring `R` on `P` by central endomorphisms, so that the sections
`G = Hom(P, -)` are `R`-modules (`CategoryTheory.coyonedaSections c`). For every complex `Y` and
every integer `n`, the `n`-th cohomology `Hⁿ(RG(Y))` is the group of morphisms `P[0] ⟶ Y[n]` in
the derived category, naturally in `Y`, and the scalar `a ∈ R` acts on these morphisms by
precomposition with the endomorphism `(c a)[0]` of `P[0]`.
-/

noncomputable section

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Limits Opposite

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [HasDerivedCategory.{v} A] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  {R : Type v} [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{v} R)]
  {P : A} (c : R →+* (End P)ᵐᵒᵖ)

/-- A natural isomorphism between the morphisms `P[0] ⟶ Y[n]` and the `n`-th cohomology of the
right derived sections `RG(Y)`, for `G = Hom(P, -)` with scalars `c`. -/
theorem nonempty_rightDerivedCoyonedaSectionsIso (n : ℤ) :
    Nonempty (shiftFunctor (DerivedCategory A) n ⋙
        preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor A 0).obj P)) ≅
      (coyonedaSections c).rightDerivedFunctor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{v} R) n ⋙
          forget₂ (ModuleCat.{v} R) AddCommGrpCat) := by
  obtain ⟨i⟩ := derived_coyoneda_evaluation P n
  let F := forget₂ (ModuleCat.{v} R) AddCommGrpCat
  let G := coyonedaSections c
  let e : G ⋙ F ≅ preadditiveCoyoneda.obj (op P) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  exact ⟨i ≪≫ Functor.isoWhiskerRight (Functor.rightDerivedFunctorNatIso e).symm _ ≪≫
    Functor.isoWhiskerRight (G.rightDerivedFunctorCompMapDerivedCategoryIso F) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G.rightDerivedFunctor (F.mapDerivedCategoryHomologyFunctorIso n).symm⟩

/-- The chosen natural isomorphism `Hom(P[0], Y[n]) ≅ Hⁿ(RG(Y))`. -/
def rightDerivedCoyonedaSectionsIso (n : ℤ) :
    shiftFunctor (DerivedCategory A) n ⋙
        preadditiveCoyoneda.obj (op ((DerivedCategory.singleFunctor A 0).obj P)) ≅
      (coyonedaSections c).rightDerivedFunctor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{v} R) n ⋙
          forget₂ (ModuleCat.{v} R) AddCommGrpCat :=
  (nonempty_rightDerivedCoyonedaSectionsIso c n).some

/-- The additive equivalence `Hom(P[0], Y[n]) ≃+ Hⁿ(RG(Y))`. -/
def rightDerivedCoyonedaSectionsAddEquiv (n : ℤ) (Y : DerivedCategory A) :
    ((DerivedCategory.singleFunctor A 0).obj P ⟶ (shiftFunctor (DerivedCategory A) n).obj Y) ≃+
      (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        ((coyonedaSections c).rightDerivedFunctor.obj Y) :=
  ((rightDerivedCoyonedaSectionsIso c n).app Y).addCommGroupIsoToAddEquiv

/-- Naturality of `Hom(P[0], Y[n]) ≃+ Hⁿ(RG(Y))` in `Y`. -/
theorem rightDerivedCoyonedaSectionsAddEquiv_naturality (n : ℤ) {Y Y' : DerivedCategory A}
    (g : Y ⟶ Y') (u : (DerivedCategory.singleFunctor A 0).obj P ⟶
      (shiftFunctor (DerivedCategory A) n).obj Y) :
    rightDerivedCoyonedaSectionsAddEquiv c n Y' (u ≫ (shiftFunctor (DerivedCategory A) n).map g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
        ((coyonedaSections c).rightDerivedFunctor.map g)).hom
        (rightDerivedCoyonedaSectionsAddEquiv c n Y u) :=
  congrArg (fun f ↦ f.hom u) ((rightDerivedCoyonedaSectionsIso c n).hom.naturality g)

omit [IsGrothendieckAbelian.{v} A] [HasDerivedCategory.{v} A] [HasDerivedCategory.{v} AddCommGrpCat.{v}]
  [HasDerivedCategory.{v} (ModuleCat.{v} R)] in
/-- If a natural isomorphism relates two functors to `R`-modules, an endomorphism sent to the
multiplication by `a` by one of them is sent to the multiplication by `a` by the other. -/
theorem map_eq_smul_id_of_iso {C : Type*} [Category C] {F F' : C ⥤ ModuleCat.{v} R} (α : F ≅ F')
    {X : C} (f : X ⟶ X) (a : R) (h : F'.map f = a • 𝟙 _) : F.map f = a • 𝟙 _ := by
  rw [← cancel_mono (α.hom.app X), α.hom.naturality f, h, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp]

omit [HasDerivedCategory.{v} AddCommGrpCat.{v}] in
/-- The endomorphism `(c a)[0][-n]` acts on `Hⁿ(RG(P[0][-n]))` as the scalar `a`, when `c a` is
central. -/
theorem homology_rightDerivedFunctor_map_shift_single (n : ℤ) (a : R)
    (hc : ∀ t : P ⟶ P, t ≫ (c a).unop.asHom = (c a).unop.asHom ≫ t) :
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
        ((coyonedaSections c).rightDerivedFunctor.map
          ((shiftFunctor (DerivedCategory A) (-n)).map
            ((DerivedCategory.singleFunctor A 0).map (c a).unop.asHom))) = a • 𝟙 _ := by
  let G := coyonedaSections c
  have : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits (coyonedaSections c))
  let α : DerivedCategory.singleFunctor A 0 ⋙ shiftFunctor (DerivedCategory A) (-n) ⋙
      G.rightDerivedFunctor ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) n ≅ G :=
    Functor.isoWhiskerLeft (DerivedCategory.singleFunctor A 0)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (G.rightDerivedFunctor.commShiftIso (-n)) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G.rightDerivedFunctor
          ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).shiftIso (-n) n 0
            (by omega))) ≪≫
      G.singleFunctorCompRightDerivedFunctorCompHomologyFunctorZeroIso
  refine map_eq_smul_id_of_iso α (c a).unop.asHom a ?_
  ext m
  change m ≫ (c a).unop.asHom = (c a).unop.asHom ≫ m
  exact hc m

/-- **Scalars act by precomposition.** Under `Hom(P[0], Y[n]) ≃+ Hⁿ(RG(Y))`, precomposition with
`(c a)[0]` is the multiplication by `a`, when `c a` is central. -/
theorem rightDerivedCoyonedaSectionsAddEquiv_smul (n : ℤ) (a : R)
    (hc : ∀ t : P ⟶ P, t ≫ (c a).unop.asHom = (c a).unop.asHom ≫ t) {Y : DerivedCategory A}
    (u : (DerivedCategory.singleFunctor A 0).obj P ⟶ (shiftFunctor (DerivedCategory A) n).obj Y) :
    rightDerivedCoyonedaSectionsAddEquiv c n Y
        ((DerivedCategory.singleFunctor A 0).map (c a).unop.asHom ≫ u) =
      a • rightDerivedCoyonedaSectionsAddEquiv c n Y u := by
  let D := DerivedCategory A
  let γ := (DerivedCategory.singleFunctor A 0).map (c a).unop.asHom
  let K := (shiftFunctor D (-n)).obj ((DerivedCategory.singleFunctor A 0).obj P)
  let ε : (DerivedCategory.singleFunctor A 0).obj P ≅ (shiftFunctor D n).obj K :=
    ((shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).symm).app _
  obtain ⟨v, rfl⟩ : ∃ v : K ⟶ Y, u = ε.hom ≫ (shiftFunctor D n).map v :=
    ⟨(shiftFunctor D n).preimage (ε.inv ≫ u), by simp⟩
  have hγ : γ ≫ ε.hom = ε.hom ≫ (shiftFunctor D n).map ((shiftFunctor D (-n)).map γ) :=
    ((shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).inv.naturality γ)
  have h := homology_rightDerivedFunctor_map_shift_single c n a hc
  rw [← Category.assoc, hγ, Category.assoc, ← Functor.map_comp,
    rightDerivedCoyonedaSectionsAddEquiv_naturality, rightDerivedCoyonedaSectionsAddEquiv_naturality,
    Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [h]
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, map_smul]

end Langlands.CategoryTheory
