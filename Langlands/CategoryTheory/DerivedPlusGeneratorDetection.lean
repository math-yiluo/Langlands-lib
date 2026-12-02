import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Category.ModuleCat.Projective
import WeilConjectures.CategoryTheory.DerivedCategory.ProjectiveSingleHom
import WeilConjectures.Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Langlands.CategoryTheory.MapBijectivity

/-!
# Detecting isomorphisms of bounded below derived categories by a projective generator
-/

noncomputable section

open CategoryTheory Limits

namespace Langlands.CategoryTheory.DerivedPlusGeneratorDetection

section Bijective

variable {C D : Type*} [Category* C] [Category* D]

/-- For an adjunction, post-composition with the unit is the transpose of the left adjoint. -/
theorem bijective_comp_unit_iff {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (W K : C) :
    Function.Bijective (fun x : W ⟶ K => x ≫ adj.unit.app K) ↔
      Function.Bijective (L.map : (W ⟶ K) → (L.obj W ⟶ L.obj K)) := by
  have hc : (fun x : W ⟶ K => x ≫ adj.unit.app K) = (adj.homEquiv W (L.obj K)) ∘ L.map := by
    funext x
    simp [Adjunction.homEquiv_unit]
  rw [hc]
  exact Function.Bijective.of_comp_iff' (Equiv.bijective _) _

end Bijective

section Generator

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A projective object `P` such that post-composition with a morphism `g` of `C` is
bijective on `Hom(P, -)` only when `g` is invertible detects isomorphisms of the derived
category: a morphism `f` is invertible as soon as post-composition with `f` is bijective on
morphisms from every shift of `P[0]`. -/
theorem isIso_of_bijective_comp_shift (P : C) [Projective P]
    (hP : ∀ {M N : C} (g : M ⟶ N), Function.Bijective (fun x : P ⟶ M => x ≫ g) → IsIso g)
    {X Y : DerivedCategory C} (f : X ⟶ Y)
    (hf : ∀ n : ℤ, Function.Bijective
      (fun x : ((DerivedCategory.singleFunctor C 0).obj P)⟦n⟧ ⟶ X => x ≫ f)) :
    IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  have h₁ : Function.Bijective
      (fun x : (DerivedCategory.singleFunctor C 0).obj P ⟶ X⟦n⟧ => x ≫ f⟦n⟧') :=
    (Langlands.CategoryTheory.bijective_comp_shift_iff _ f n).2 (hf (-n))
  have h₂ : IsIso ((DerivedCategory.homologyFunctor C 0).map (f⟦n⟧')) := by
    apply hP
    have hc : (fun x : P ⟶ (DerivedCategory.homologyFunctor C 0).obj (X⟦n⟧) =>
          x ≫ (DerivedCategory.homologyFunctor C 0).map (f⟦n⟧')) =
        (DerivedCategory.singleFunctorZeroHomEquiv P _) ∘
          (fun x : (DerivedCategory.singleFunctor C 0).obj P ⟶ X⟦n⟧ => x ≫ f⟦n⟧') ∘
            (DerivedCategory.singleFunctorZeroHomEquiv P _).symm := by
      funext x
      obtain ⟨y, rfl⟩ := (DerivedCategory.singleFunctorZeroHomEquiv P (X⟦n⟧)).surjective x
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      simp [Category.assoc, Functor.map_comp]
    rw [hc]
    exact (Equiv.bijective _).comp (h₁.comp (Equiv.bijective _))
  have e := (DerivedCategory.homologyFunctor C 0).isoShift n
  have h₃ := e.hom.naturality f
  have : IsIso ((e.hom.app X ≫ ((DerivedCategory.homologyFunctor C 0).shift n).map f)) := by
    rw [← h₃]
    dsimp
    infer_instance
  have h₄ : IsIso (((DerivedCategory.homologyFunctor C 0).shift n).map f) :=
    IsIso.of_isIso_comp_left (e.hom.app X) _
  exact h₄

/-- The bounded below form of `isIso_of_bijective_comp_shift`. -/
theorem isIso_of_bijective_comp_shift_plus (P : C) [Projective P]
    (hP : ∀ {M N : C} (g : M ⟶ N), Function.Bijective (fun x : P ⟶ M => x ≫ g) → IsIso g)
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y)
    (hf : ∀ n : ℤ, Function.Bijective
      (fun x : ((DerivedCategory.Plus.singleFunctor C 0).obj P)⟦n⟧ ⟶ X => x ≫ f)) :
    IsIso f := by
  have : IsIso (DerivedCategory.Plus.ι.map f) := by
    refine isIso_of_bijective_comp_shift P hP _ (fun n => ?_)
    let e := (shiftFunctor _ n).mapIso ((DerivedCategory.Plus.singleFunctorιIso C 0).app P).symm ≪≫
      ((DerivedCategory.Plus.ι.commShiftIso n).app _).symm
    let Φ : ∀ Z : DerivedCategory.Plus C,
        (((DerivedCategory.Plus.singleFunctor C 0).obj P)⟦n⟧ ⟶ Z) ≃
          (((DerivedCategory.singleFunctor C 0).obj P)⟦n⟧ ⟶ DerivedCategory.Plus.ι.obj Z) :=
      fun Z => DerivedCategory.TStructure.t.plus.fullyFaithfulι.homEquiv.trans
        (e.homCongr (Iso.refl _)).symm
    convert (Φ Y).bijective.comp ((hf n).comp (Φ X).symm.bijective) using 1
    funext x
    change x ≫ DerivedCategory.Plus.ι.map f = e.hom ≫ DerivedCategory.Plus.ι.map
      (DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimage (e.inv ≫ x ≫ 𝟙 _) ≫ f) ≫ 𝟙 _
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    simp
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι f

end Generator

section ModuleCat

variable {R : Type*} [Ring R]

/-- Post-composition on `Hom(R, -)` detects isomorphisms of `R`-modules. -/
theorem isIso_of_bijective_comp_self {M N : ModuleCat R} (g : M ⟶ N)
    (hg : Function.Bijective (fun x : ModuleCat.of R R ⟶ M => x ≫ g)) : IsIso g := by
  let e : ∀ (L : ModuleCat R), (ModuleCat.of R R ⟶ L) ≃ L := fun L =>
    (ModuleCat.selfHomAddEquiv R L).toEquiv
  have hc : (g.hom : M → N) = (e N) ∘ (fun x : ModuleCat.of R R ⟶ M => x ≫ g) ∘ (e M).symm := by
    funext m
    simp [e, ModuleCat.selfHomAddEquiv]
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (g.hom : M → N)
  rw [hc]
  exact (Equiv.bijective _).comp (hg.comp (Equiv.bijective _))

end ModuleCat

section Adjunction

variable {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory A]
  {R : Type*} [Ring R] [HasDerivedCategory (ModuleCat R)]
  {E : ModuleCat R ⥤ A} {H : A ⥤ ModuleCat R} [E.Additive] [H.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- Let `E ⊣ H` with `E : ModuleCat R ⥤ A` exact. A morphism `φ` of `D⁺(A)` becomes invertible
under the right derived functor of `H` as soon as post-composition with `φ` is bijective on
morphisms from every shift of `E(R)[0]`. -/
theorem isIso_rightDerivedFunctorPlus_map_of_bijective (adj : E ⊣ H)
    {K K' : DerivedCategory.Plus A} (φ : K ⟶ K')
    (hφ : ∀ n : ℤ, Function.Bijective
      (fun x : ((DerivedCategory.Plus.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)))⟦n⟧ ⟶ K =>
        x ≫ φ)) :
    IsIso (H.rightDerivedFunctorPlus.map φ) := by
  refine isIso_of_bijective_comp_shift_plus (ModuleCat.of R R) isIso_of_bijective_comp_self _
    (fun n => ?_)
  refine (Langlands.CategoryTheory.bijective_comp_iff_of_adjunction adj.derivedPlus _ φ).1 ?_
  let e : E.mapDerivedCategoryPlus.obj
        (((DerivedCategory.Plus.singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦n⟧) ≅
      ((DerivedCategory.Plus.singleFunctor A 0).obj (E.obj (ModuleCat.of R R)))⟦n⟧ :=
    (E.mapDerivedCategoryPlus.commShiftIso n).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (ModuleCat.of R R)) ≪≫
    (shiftFunctor _ n).mapIso ((E.mapDerivedCategoryPlusSingleFunctor 0).app (ModuleCat.of R R))
  convert (e.homCongr (Iso.refl _)).symm.bijective.comp
    ((hφ n).comp (e.homCongr (Iso.refl _)).bijective) using 1
  funext x
  simp [Iso.homCongr]

end Adjunction

section ExtMap

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The map induced by an exact functor on `Ext` groups is bijective exactly when the induced
functor of derived categories is bijective on the corresponding shifted morphisms. -/
theorem bijective_mapExactFunctor_iff [HasExt C] [HasExt D] (X Y : C) (m : ℕ) :
    Function.Bijective (fun e : Abelian.Ext X Y m => e.mapExactFunctor F) ↔
      Function.Bijective (F.mapDerivedCategory.map :
        ((DerivedCategory.singleFunctor C 0).obj X ⟶ ((DerivedCategory.singleFunctor C 0).obj Y)⟦(m : ℤ)⟧) → _) := by
  let e₁ := (F.mapDerivedCategorySingleFunctor 0).app X
  let e₂ := (F.mapDerivedCategory.commShiftIso (m : ℤ)).app ((DerivedCategory.singleFunctor C 0).obj Y) ≪≫
    (shiftFunctor _ (m : ℤ)).mapIso ((F.mapDerivedCategorySingleFunctor 0).app Y)
  have hc : (Abelian.Ext.homEquiv : Abelian.Ext (F.obj X) (F.obj Y) m ≃ _) ∘
        (fun e : Abelian.Ext X Y m => e.mapExactFunctor F) =
      (e₁.homCongr e₂) ∘ F.mapDerivedCategory.map ∘ (Abelian.Ext.homEquiv : Abelian.Ext X Y m ≃ _) := by
    funext x
    have := Abelian.Ext.mapExactFunctor_hom F x
    simp only [Function.comp_apply]
    change (x.mapExactFunctor F).hom = _
    rw [this]
    simp [e₁, e₂, Iso.homCongr_apply, ShiftedHom.map]
  constructor
  · intro h
    have h' := hc ▸ (Equiv.bijective _).comp h
    exact (Function.Bijective.of_comp_iff _ (Equiv.bijective _)).1
      ((Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1 h')
  · intro h
    have h' := (Equiv.bijective (e₁.homCongr e₂)).comp (h.comp (Equiv.bijective
      (Abelian.Ext.homEquiv : Abelian.Ext X Y m ≃ _)))
    rw [← hc] at h'
    exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1 h'

/-- The map induced by an exact functor on `Ext^m(X, Y)` is bijective exactly when the induced
functor of bounded below derived categories is bijective on morphisms `X[0]⟦-m⟧ ⟶ Y[0]`. -/
theorem bijective_mapExactFunctor_iff_plus [HasExt C] [HasExt D] (X Y : C) (m : ℕ) :
    Function.Bijective (fun e : Abelian.Ext X Y m => e.mapExactFunctor F) ↔
      Function.Bijective (F.mapDerivedCategoryPlus.map :
        (((DerivedCategory.Plus.singleFunctor C 0).obj X)⟦-(m : ℤ)⟧ ⟶
          (DerivedCategory.Plus.singleFunctor C 0).obj Y) → _) := by
  rw [Langlands.CategoryTheory.bijective_map_iff_of_square _ _ _ _
    F.mapDerivedCategoryPlusCompatibility
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _)
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _)]
  rw [Langlands.CategoryTheory.bijective_map_iff_of_iso F.mapDerivedCategory
    ((DerivedCategory.Plus.ι.commShiftIso (-(m : ℤ))).app _ ≪≫
      (shiftFunctor _ (-(m : ℤ))).mapIso ((DerivedCategory.Plus.singleFunctorιIso C 0).app X))
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app Y)]
  rw [Langlands.CategoryTheory.bijective_map_shift_left_iff, neg_neg]
  exact bijective_mapExactFunctor_iff F X Y m

/-- In the bounded below derived categories: if the maps induced by an exact functor on all
`Ext` groups from `X` to `Y` are bijective, so is the induced functor on morphisms from every
shift of `X[0]` to `Y[0]`. -/
theorem bijective_mapDerivedCategoryPlus_map_of_bijective_mapExactFunctor
    [HasExt C] [HasExt D] (X Y : C)
    (h : ∀ m : ℕ, Function.Bijective (fun e : Abelian.Ext X Y m => e.mapExactFunctor F))
    (n : ℤ) :
    Function.Bijective (F.mapDerivedCategoryPlus.map :
      (((DerivedCategory.Plus.singleFunctor C 0).obj X)⟦n⟧ ⟶
        (DerivedCategory.Plus.singleFunctor C 0).obj Y) → _) := by
  obtain hn | hn := le_or_gt n 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    exact (bijective_mapExactFunctor_iff_plus F X Y m).1 (h m)
  rw [Langlands.CategoryTheory.bijective_map_iff_of_square _ _ _ _
    F.mapDerivedCategoryPlusCompatibility
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _)
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _)]
  rw [Langlands.CategoryTheory.bijective_map_iff_of_iso F.mapDerivedCategory
    ((DerivedCategory.Plus.ι.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso ((DerivedCategory.Plus.singleFunctorιIso C 0).app X))
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app Y)]
  have hz : ∀ x : ((DerivedCategory.singleFunctor C 0).obj X)⟦n⟧ ⟶
      (DerivedCategory.singleFunctor C 0).obj Y, x = 0 := fun x => by
    have := DerivedCategory.TStructure.t.isLE_shift
      ((DerivedCategory.singleFunctor C 0).obj X) 0 n (-n) (by omega)
    exact DerivedCategory.TStructure.t.zero x (-n) 0 (by omega)
  have hz' : ∀ x : F.mapDerivedCategory.obj (((DerivedCategory.singleFunctor C 0).obj X)⟦n⟧) ⟶
      F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C 0).obj Y), x = 0 := fun x => by
    have := DerivedCategory.TStructure.t.isLE_shift
      ((DerivedCategory.singleFunctor C 0).obj X) 0 n (-n) (by omega)
    have := F.isLE_mapDerivedCategory_obj (((DerivedCategory.singleFunctor C 0).obj X)⟦n⟧) (-n)
    have := F.isGE_mapDerivedCategory_obj ((DerivedCategory.singleFunctor C 0).obj Y) 0
    exact DerivedCategory.TStructure.t.zero x (-n) 0 (by omega)
  exact ⟨fun a b _ => (hz a).trans (hz b).symm,
    fun y => ⟨0, by rw [hz' y, Functor.map_zero]⟩⟩

end ExtMap

end Langlands.CategoryTheory.DerivedPlusGeneratorDetection
