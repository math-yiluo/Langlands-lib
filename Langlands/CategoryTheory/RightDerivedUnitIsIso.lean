import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction

/-!
# Right derived functors inverting a derived unit

Let `f ⊣ g` be an adjunction between abelian categories, `g : D ⥤ C` preserving K-injective
complexes, and let `G : C ⥤ E` be an additive functor. Suppose that `G` inverts the unit
`M ⟶ g (f M)` of the adjunction on every object, and that `g ⋙ G` sends quasi-isomorphisms of
complexes to quasi-isomorphisms. Then `RG` inverts the unit `Y ⟶ Rg (L Y)` of any derived
adjunction `L ⊣ Rg` whose unit is computed on the homotopy category by the unit of `f ⊣ g`
(`isIso_rightDerivedFunctor_map_derivedUnit`).

The proof computes on a K-injective complex `I` with `Y ≅ Q I`. If `Z = f I` and `Z ⟶ J` is a
K-injective resolution, the derived unit is identified with the morphism `I ⟶ g J` of
K-injective complexes, and `G` of this morphism is the composite of the degreewise invertible
`G I ⟶ G (g Z)` and the quasi-isomorphism `G (g Z) ⟶ G (g J)`
(`isIso_rightDerivedFunctor_map_comp_rightDerivedFunctorUnit`).
-/

noncomputable section

open CategoryTheory Limits Abelian

namespace Langlands.DerivedUnit

section Localization

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- A morphism of complexes becomes invertible in the derived category through the homotopy
category exactly when it is a quasi-isomorphism. -/
theorem isIso_Qh_map_quotient_map_iff {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ)) ↔
      QuasiIso φ := by
  have h := DerivedCategory.quotientCompQhIso_hom_naturality φ
  refine (isIso_comp_right_iff _ ((DerivedCategory.quotientCompQhIso A).hom.app L)).symm.trans ?_
  refine (congrArg IsIso h).to_iff.trans ?_
  exact (isIso_comp_left_iff _ _).trans (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) φ)

end Localization

section QuasiIso

variable {B E : Type*} [Category B] [Abelian B] [Category E] [Abelian E]

/-- A functor isomorphic to a homology-preserving functor preserves quasi-isomorphisms of
cochain complexes. -/
theorem quasiIso_map_of_iso {F H : B ⥤ E} [F.Additive] [H.Additive] [H.PreservesHomology]
    (e : F ≅ H) {K L : CochainComplex B ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let e' := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  have h := e'.hom.naturality φ
  have h' : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ ≫ e'.hom.app L) := by
    rw [h]
    infer_instance
  exact (quasiIso_iff_comp_right _ (e'.hom.app L)).1 h'

end QuasiIso

section DerivedUnit

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions D]
  (g : D ⥤ C) [g.Additive] [g.PreservesKInjectiveComplexes] (G : C ⥤ E) [G.Additive]

/-- Let `η : I ⟶ g Z` be a morphism from a K-injective complex which `G` inverts in each
degree, and assume that `g ⋙ G` preserves quasi-isomorphisms. Then `RG` inverts the composite
of `η` with the unit `g Z ⟶ Rg Z` of the right derived functor of `g`. -/
theorem isIso_rightDerivedFunctor_map_comp_rightDerivedFunctorUnit
    (hgG : ∀ ⦃Z Z' : CochainComplex D ℤ⦄ (i : Z ⟶ Z'), QuasiIso i →
      QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((g.mapHomologicalComplex (ComplexShape.up ℤ)).map i)))
    (I : CochainComplex C ℤ) [I.IsKInjective] (Z : CochainComplex D ℤ)
    (η : I ⟶ (g.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z)
    (hη : ∀ n, IsIso (G.map (η.f n))) :
    IsIso (G.rightDerivedFunctor.map
      (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map η) ≫
        g.rightDerivedFunctorUnit.app
          ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj Z))) := by
  obtain ⟨J, _, i, _, hi⟩ := HasKInjectiveResolutions.exists_isKInjective Z
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let q' := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let ρ := g.rightDerivedFunctorUnit
  let σ := G.rightDerivedFunctorUnit
  let w := η ≫ (g.mapHomologicalComplex (ComplexShape.up ℤ)).map i
  have h₁ : (DerivedCategory.Qh.map (q.map η) ≫ ρ.app (q'.obj Z)) ≫
      g.rightDerivedFunctor.map (DerivedCategory.Qh.map (q'.map i)) =
      DerivedCategory.Qh.map (q.map w) ≫ ρ.app (q'.obj J) := by
    have hn : DerivedCategory.Qh.map (q.map ((g.mapHomologicalComplex (ComplexShape.up ℤ)).map i)) ≫
        ρ.app (q'.obj J) =
        ρ.app (q'.obj Z) ≫ g.rightDerivedFunctor.map (DerivedCategory.Qh.map (q'.map i)) :=
      ρ.naturality (q'.map i)
    have hw : DerivedCategory.Qh.map (q.map w) =
        DerivedCategory.Qh.map (q.map η) ≫
          DerivedCategory.Qh.map (q.map ((g.mapHomologicalComplex (ComplexShape.up ℤ)).map i)) :=
      (congrArg DerivedCategory.Qh.map (q.map_comp _ _)).trans (DerivedCategory.Qh.map_comp _ _)
    rw [hw, Category.assoc, Category.assoc, hn]
  have hQi : IsIso (DerivedCategory.Qh.map (q'.map i)) := (isIso_Qh_map_quotient_map_iff i).2 hi
  have hRi : IsIso (g.rightDerivedFunctor.map (DerivedCategory.Qh.map (q'.map i))) :=
    Functor.map_isIso _ _
  have hρJ : IsIso (ρ.app (q'.obj J)) := inferInstance
  have hgJ : CochainComplex.IsKInjective ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) :=
    inferInstance
  have hσI : IsIso (σ.app (q.obj I)) := inferInstance
  have hσJ : IsIso (σ.app (q.obj ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))) :=
    inferInstance
  have hGw : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map w) := by
    have : ∀ n, IsIso (((G.mapHomologicalComplex (ComplexShape.up ℤ)).map η).f n) := hη
    have : IsIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map η) :=
      HomologicalComplex.Hom.isIso_of_components _
    have := hgG i hi
    rw [Functor.map_comp]
    infer_instance
  have hQGw : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map w))) :=
    (isIso_Qh_map_quotient_map_iff _).2 hGw
  have h₃ : DerivedCategory.Qh.map ((HomotopyCategory.quotient E (ComplexShape.up ℤ)).map
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map w)) ≫
        σ.app (q.obj ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) =
      σ.app (q.obj I) ≫ G.rightDerivedFunctor.map (DerivedCategory.Qh.map (q.map w)) :=
    σ.naturality (q.map w)
  have hRw : IsIso (G.rightDerivedFunctor.map (DerivedCategory.Qh.map (q.map w))) := by
    have h₄ : IsIso (σ.app (q.obj I) ≫
        G.rightDerivedFunctor.map (DerivedCategory.Qh.map (q.map w))) := by
      rw [← h₃]
      infer_instance
    exact (isIso_comp_left_iff _ _).1 h₄
  have h₅ : IsIso (G.rightDerivedFunctor.map ((DerivedCategory.Qh.map (q.map η) ≫
      ρ.app (q'.obj Z)) ≫ g.rightDerivedFunctor.map (DerivedCategory.Qh.map (q'.map i)))) := by
    rw [h₁, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h₅
  exact (isIso_comp_right_iff _ _).1 h₅

/-- Let `L ⊣ Rg` be an adjunction whose unit on the homotopy category is computed by the unit of
an adjunction `f ⊣ g`, through an isomorphism `b Y : L (Qh Y) ≅ Qh (f Y)`. If `G` inverts the
unit of `f ⊣ g` and `g ⋙ G` preserves quasi-isomorphisms, then `RG` inverts the unit of
`L ⊣ Rg`. -/
theorem isIso_rightDerivedFunctor_map_derivedUnit {f : C ⥤ D} [f.Additive] (adj : f ⊣ g)
    {L : DerivedCategory C ⥤ DerivedCategory D} (adjD : L ⊣ g.rightDerivedFunctor)
    (b : ∀ Y : HomotopyCategory C (ComplexShape.up ℤ),
      L.obj (DerivedCategory.Qh.obj Y) ≅
        DerivedCategory.Qh.obj ((f.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y))
    (hfac : ∀ Y, adjD.unit.app (DerivedCategory.Qh.obj Y) ≫
        g.rightDerivedFunctor.map (b Y).hom =
      DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app Y) ≫
        g.rightDerivedFunctorUnit.app ((f.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y))
    (hη : ∀ M, IsIso (G.map (adj.unit.app M)))
    (hgG : ∀ ⦃Z Z' : CochainComplex D ℤ⦄ (i : Z ⟶ Z'), QuasiIso i →
      QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((g.mapHomologicalComplex (ComplexShape.up ℤ)).map i)))
    (Y : DerivedCategory C) :
    IsIso (G.rightDerivedFunctor.map (adjD.unit.app Y)) := by
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isKInjective Y
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e' : Y ≅ DerivedCategory.Qh.obj (q.obj I) :=
    e ≪≫ ((DerivedCategory.quotientCompQhIso C).app I).symm
  have hA := isIso_rightDerivedFunctor_map_comp_rightDerivedFunctorUnit g G hgG I
    ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app I) (fun n => hη (I.X n))
  have hf := hfac (q.obj I)
  rw [Adjunction.mapHomotopyCategory_unit_app_quotient] at hf
  have hI : IsIso (G.rightDerivedFunctor.map (adjD.unit.app (DerivedCategory.Qh.obj (q.obj I)))) := by
    have h : IsIso (G.rightDerivedFunctor.map (adjD.unit.app (DerivedCategory.Qh.obj (q.obj I)) ≫
        g.rightDerivedFunctor.map (b (q.obj I)).hom)) := by
      rw [hf]
      exact hA
    rw [Functor.map_comp] at h
    exact (isIso_comp_right_iff _ _).1 h
  have hn : e'.hom ≫ adjD.unit.app (DerivedCategory.Qh.obj (q.obj I)) =
      adjD.unit.app Y ≫ g.rightDerivedFunctor.map (L.map e'.hom) :=
    adjD.unit.naturality e'.hom
  have h : IsIso (G.rightDerivedFunctor.map
      (adjD.unit.app Y ≫ g.rightDerivedFunctor.map (L.map e'.hom))) := by
    rw [← hn, Functor.map_comp]
    infer_instance
  rw [Functor.map_comp] at h
  exact (isIso_comp_right_iff _ _).1 h

end DerivedUnit

end Langlands.DerivedUnit
