import Langlands.Geometry.RationalChern
import Langlands.Geometry.KummerTateProof
import Langlands.Geometry.ProEtaleChernProof
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Finite.FiniteBoundaryExactTransport

/-! # Exact transport of the Kummer class to the Tate twist -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.SpTowerClasses
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

open Perverse KummerTate ProEtaleKummer

namespace RationalChern

section Exact

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
  [Abelian C] [Abelian D] [Abelian E] [Abelian H]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory H]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma transport_add {A B : C} (n : ℤ)
    (x y : (DerivedCategory.singleFunctor C 0).obj A ⟶
      ((DerivedCategory.singleFunctor C 0).obj B)⟦n⟧) :
    mapSingleArrow F n (x + y) = mapSingleArrow F n x + mapSingleArrow F n y := by
  simp only [mapSingleArrow, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- If the coefficient maps commute with a square of exact functors, so do
classes obtained by applying those functors and changing the target. -/
private lemma transport_square
    (G : E ⥤ H) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (P : C ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (Q : D ⥤ H) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (e : F ⋙ Q ≅ P ⋙ G) {A B : C} {A' B' : E} {T : D} {T' : H}
    (i : P.obj A ⟶ A') (a : P.obj B ⟶ B') (j : F.obj B ⟶ T)
    (j' : G.obj B' ⟶ T') (t : Q.obj T ⟶ T')
    (ht : Q.map j ≫ t = e.hom.app B ≫ G.map a ≫ j') (n : ℤ)
    (x : (DerivedCategory.singleFunctor C 0).obj A ⟶
      ((DerivedCategory.singleFunctor C 0).obj B)⟦n⟧)
    (y : (DerivedCategory.singleFunctor E 0).obj A' ⟶
      ((DerivedCategory.singleFunctor E 0).obj B')⟦n⟧)
    (h : mapSingleArrow P n x ≫ ((DerivedCategory.singleFunctor E 0).map a)⟦n⟧' =
      (DerivedCategory.singleFunctor E 0).map i ≫ y) :
    mapSingleArrow Q n (mapSingleArrow F n x ≫ ((DerivedCategory.singleFunctor D 0).map j)⟦n⟧') ≫
        ((DerivedCategory.singleFunctor H 0).map t)⟦n⟧' =
      (DerivedCategory.singleFunctor H 0).map (e.hom.app A ≫ G.map i) ≫
        mapSingleArrow G n y ≫ ((DerivedCategory.singleFunctor H 0).map j')⟦n⟧' := by
  have h' := congrArg (mapSingleArrow G n) h
  rw [mapSingleArrow_postcompose, mapSingleArrow_precompose, mapSingleArrow_composite] at h'
  rw [mapSingleArrow_postcompose, mapSingleArrow_composite, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ht]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (mapSingleArrow_natIso _ _ e n x), reassoc_of% h']

end Exact

private lemma unitor_square {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (Q : C ⥤ D) [Q.Monoidal]
    {A T : C} {A' T' B : D} (r : A ⟶ T) (r' : A' ⟶ T') (e : Q.obj T ≅ T')
    (c : Q.obj A ⟶ B) (a : B ⟶ A') (h : Q.map r ≫ e.hom = c ≫ a ≫ r') :
    Q.map (r ≫ (λ_ T).inv) ≫ ((Functor.Monoidal.μIso Q (𝟙_ C) T).symm ≪≫
        ((Functor.Monoidal.εIso Q).symm ⊗ᵢ e)).hom = c ≫ a ≫ r' ≫ (λ_ T').inv := by
  rw [Functor.map_comp, Category.assoc, ← Category.assoc a, ← Category.assoc c, ← h,
    Category.assoc, leftUnitor_inv_naturality, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.μIso_inv, MonoidalCategory.tensorHom_def, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc]

attribute [local instance 100001] finiteIntegralAbDerived RationalChern.derived

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma additive (X : Scheme.{u}) (h : (sequence X ℓ).ShortExact) (L M : X.Pic) :
    chern ℓ X h (L * M) = chern ℓ X h L + chern ℓ X h M := by
  unfold chern
  rw [ProEtaleChern.additive, transport_add, Preadditive.add_comp]

variable {k : Type u} [Field k] [NeZero (ℓ : k)] {X Y : Scheme.{u}} (g : X ⟶ Y)
  (f : Y ⟶ Spec (.of k))

-- Use the same strong monoidal structure as `upperStarTateTwistNatIso`.
attribute [local instance 100001] CondensedRing.monoidal_upperStar

lemma toTwist_naturality :
    (pull ℓ g).map (toTwist ℓ Y) ≫ (upperStarTateTwistIso ℓ g f 1).hom =
      (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) g).hom.app
        (roots Y ℓ) ≫ (free ℓ X).map (pullRoots ℓ g) ≫ toTwist ℓ X :=
  unitor_square (pull ℓ g) (rational Y ℓ) (rational X ℓ) (upperStarTateTwistOneIso ℓ g f)
    _ _ (rational_naturality ℓ g f)

lemma naturality (hX : (sequence X ℓ).ShortExact) (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic) :
    mapSingleArrow (pull ℓ g) 2 (chern ℓ Y hY L) ≫
        ((DerivedCategory.singleFunctor (Modules ℓ X) 0).map
          (upperStarTateTwistIso ℓ g f 1).hom)⟦(2 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (Modules ℓ X) 0).map (pullSource ℓ g) ≫
        chern ℓ X hX (Scheme.Pic.map g L) :=
  transport_square (free ℓ Y) (free ℓ X) (pullAb g) (pull ℓ g)
    (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) g)
    (ProEtaleChern.pullInt g) (pullRoots ℓ g) (toTwist ℓ Y) (toTwist ℓ X)
    (upperStarTateTwistIso ℓ g f 1).hom (toTwist_naturality ℓ g f) 2
    (ProEtaleChern.chern Y ℓ hY L) (ProEtaleChern.chern X ℓ hX (Scheme.Pic.map g L))
    (ProEtaleChern.naturality ℓ g (pullRoots ℓ g) (pullRoots_pr ℓ g) hX hY L)

end RationalChern

theorem rationalChern : RationalChernStatement.{u} := by
  intro ℓ _
  refine ⟨RationalChern.additive ℓ, ?_⟩
  intro k _ _ X Y g f hX hY L
  exact RationalChern.naturality ℓ g f hX hY L

end Langlands.Geometry
