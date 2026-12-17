import Langlands.Geometry.ProEtaleChern
import Langlands.Geometry.ProEtaleKummerProof
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Line.TowerLineBundleEtaleClassAdditive
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Line.LineBundleProEtaleClassPullback
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.FiniteExactArrow.FiniteExactArrowCalculus

/-! # Pulling back the Kummer boundary of a Picard class -/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.SpTowerClasses

universe u

namespace Langlands.Geometry

open KummerTate ProEtaleKummer

attribute [local instance 100001] finiteIntegralAbDerived

namespace ProEtaleChern

variable {X Y : Scheme.{u}} (ℓ : ℕ) (g : X ⟶ Y)

abbrev pb := upperStar AddCommGrpCat.{u+1} g

/-- The comparison on units, given by restricting units to the base change of a chart. -/
def pullGm : (pb g).obj (Scheme.ProEt.gmSheaf Y) ⟶ Scheme.ProEt.gmSheaf X :=
  ((upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _).symm (unitsDirect g)

/-- Restricting a root and forgetting to units commute on each chart. -/
lemma roots_direct (N : ℕ) :
    Scheme.proEtaleRootsOfUnityInclusion Y N ≫ unitsDirect g =
      Scheme.proEtaleRootsOfUnityDirectImageMap g N ≫
        (lowerStar AddCommGrpCat.{u+1} g).map (Scheme.proEtaleRootsOfUnityInclusion X N) := by
  ext U x
  let V := (Scheme.proEtaleBaseChange g).op.obj U
  let y := (Scheme.proEtaleRootsOfUnityDirectImageMap g N).hom.app U x
  change (unitsDirect g).hom.app U ((Scheme.proEtaleRootsOfUnityInclusion Y N).hom.app U x) =
    (Scheme.proEtaleRootsOfUnityInclusion X N).hom.app V y
  rw [← (Scheme.existsUnique_proEtaleRootsOfUnitySections X N V).exists.choose_spec y,
      ← (Scheme.existsUnique_proEtaleRootsOfUnitySections Y N U).exists.choose_spec x]
  apply ULift.ext
  exact congrArg (fun z => Additive.ofMul (Additive.toMul z).val)
    (purity_rootDirectImage_sections g N U x).symm

lemma kernel_pull (N : ℕ) :
    (pb g).map (Scheme.proEtaleRootsOfUnityInclusion Y N) ≫ pullGm g =
      Scheme.proEtaleRootsOfUnityInverseImageMap g N ≫ Scheme.proEtaleRootsOfUnityInclusion X N := by
  apply ((upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have he : (upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _
      (Scheme.proEtaleRootsOfUnityInverseImageMap g N) =
      Scheme.proEtaleRootsOfUnityDirectImageMap g N :=
    Equiv.apply_symm_apply ((upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _)
      (Scheme.proEtaleRootsOfUnityDirectImageMap g N)
  have hu : (upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _
      (pullGm g) = unitsDirect g :=
    Equiv.apply_symm_apply ((upperStarLowerStarAdjunction AddCommGrpCat.{u+1} g).homEquiv _ _)
      (unitsDirect g)
  refine (congrArg (Scheme.proEtaleRootsOfUnityInclusion Y N ≫ ·) hu).trans ?_
  exact (roots_direct g N).trans (congrArg
    (· ≫ (lowerStar AddCommGrpCat.{u+1} g).map (Scheme.proEtaleRootsOfUnityInclusion X N)) he.symm)

private lemma compose {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B T : C} {P Q U : D} (i : A ⟶ B) (j : B ⟶ T) (r : P ⟶ Q) (s : Q ⟶ U)
    (a : F.obj A ⟶ P) (b : F.obj B ⟶ Q) (c : F.obj T ⟶ U)
    (hi : F.map i ≫ b = a ≫ r) (hj : F.map j ≫ c = b ≫ s) :
    F.map (i ≫ j) ≫ c = a ≫ r ≫ s := by
  rw [Functor.map_comp, Category.assoc, hj, ← Category.assoc, hi, Category.assoc]

lemma inc_pull (N : ℕ) : (pb g).map (inc Y N) ≫ pullGm g =
    upperStarRootsOfUnitySheafHom g N ≫ inc X N :=
  compose (pb g) (rootsOfUnitySheafIsoKernel Y N).hom (Scheme.proEtaleRootsOfUnityInclusion Y N)
    (rootsOfUnitySheafIsoKernel X N).hom (Scheme.proEtaleRootsOfUnityInclusion X N)
    (upperStarRootsOfUnitySheafHom g N) (Scheme.proEtaleRootsOfUnityInverseImageMap g N)
    (pullGm g) (purity_rootsOfUnitySheafIsoKernel_upperStar g N) (kernel_pull g N)

/-- Pull the unit projections back individually to obtain a cone over the units on `X`. -/
def unitCone : Cone (ProEtaleKummer.units X ℓ) where
  pt := (pb g).obj (limit (ProEtaleKummer.units Y ℓ))
  π := NatTrans.ofOpSequence (fun n => (pb g).map (unitProj Y ℓ n) ≫ pullGm g) (by
    intro n
    rw [units_map]
    refine (Category.id_comp _).trans ?_
    have h : (pb g).map (ℓ • 𝟙 (Scheme.ProEt.gmSheaf Y)) ≫ pullGm g =
        pullGm g ≫ (ℓ • 𝟙 (Scheme.ProEt.gmSheaf X)) := by
      rw [Functor.map_nsmul, (pb g).map_id, Preadditive.comp_nsmul,
        Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
    refine (congrArg (fun z => (pb g).map z ≫ pullGm g) (step Y ℓ n).symm).trans ?_
    rw [Functor.map_comp, Category.assoc, h]
    exact (Category.assoc _ _ _).symm)

/-- The comparison of limits obtained from the cone of pulled-back projections. -/
def pullTower :
    (pb g).obj (limit (ProEtaleKummer.units Y ℓ)) ⟶ limit (ProEtaleKummer.units X ℓ) :=
  limit.lift _ (unitCone ℓ g)

lemma pullTower_π (n : ℕ) :
    pullTower ℓ g ≫ unitProj X ℓ n = (pb g).map (unitProj Y ℓ n) ≫ pullGm g :=
  limit.lift_π (unitCone ℓ g) (op n)

lemma f_π (Z : Scheme.{u}) (n : ℕ) : (sequence Z ℓ).f ≫ unitProj Z ℓ n =
    pr Z ℓ n ≫ inc Z (ℓ ^ n) := by
  rw [pr_inc]
  exact proj Z ℓ n

variable (a : (pb g).obj (roots Y ℓ) ⟶ roots X ℓ)
    (ha : ∀ n, a ≫ pr X ℓ n = (pb g).map (pr Y ℓ n) ≫ upperStarRootsOfUnitySheafHom g (ℓ ^ n))

private lemma compare {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B T : C} {P Q U : D} (i : A ⟶ B) (j : B ⟶ T) (r : P ⟶ Q) (s : Q ⟶ U)
    (a : F.obj A ⟶ P) (b : F.obj B ⟶ Q) (c : F.obj T ⟶ U)
    (hj : b ≫ s = F.map j ≫ c) (hi : F.map (i ≫ j) ≫ c = a ≫ r ≫ s) :
    (F.map i ≫ b) ≫ s = (a ≫ r) ≫ s := by
  rw [Category.assoc, hj, ← Category.assoc, ← Functor.map_comp, hi, Category.assoc]

include ha in
lemma kernel_square : (pb g).map (sequence Y ℓ).f ≫ pullTower ℓ g = a ≫ (sequence X ℓ).f := by
  apply limit.hom_ext
  rintro ⟨n⟩
  refine compare (pb g) (sequence Y ℓ).f (unitProj Y ℓ n) (sequence X ℓ).f (unitProj X ℓ n)
    a (pullTower ℓ g) (pullGm g) (pullTower_π ℓ g n) ?_
  refine (congrArg (fun z => (pb g).map z ≫ pullGm g) (f_π ℓ Y n)).trans ?_
  refine Eq.trans ?_ (congrArg (a ≫ ·) (f_π ℓ X n).symm)
  exact compose (pb g) (pr Y ℓ n) (inc Y (ℓ ^ n)) (pr X ℓ n) (inc X (ℓ ^ n))
    a (upperStarRootsOfUnitySheafHom g (ℓ ^ n)) (pullGm g) (ha n).symm (inc_pull g _)

/-- The given comparison on compatible roots extends to both terms of the units sequence. -/
def pullSequence (ha : ∀ n, a ≫ pr X ℓ n =
    (pb g).map (pr Y ℓ n) ≫ upperStarRootsOfUnitySheafHom g (ℓ ^ n)) :
    (sequence Y ℓ).map (pb g) ⟶ sequence X ℓ where
  τ₁ := a
  τ₂ := pullTower ℓ g
  τ₃ := pullGm g
  comm₁₂ := (kernel_square ℓ g a ha).symm
  comm₂₃ := pullTower_π ℓ g 0

/-- Naturality of the shifted boundary for a commuting square of degree-one classes. -/
private lemma boundary {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    {s t : ShortComplex D} (hs : s.ShortExact) (ht : t.ShortExact) (k : s ⟶ t)
    {P Q : D} (d : P ⟶ Q)
    (x : (DerivedCategory.singleFunctor D 0).obj P ⟶
      ((DerivedCategory.singleFunctor D 0).obj s.X₃)⟦(1 : ℤ)⟧)
    (y : (DerivedCategory.singleFunctor D 0).obj Q ⟶
      ((DerivedCategory.singleFunctor D 0).obj t.X₃)⟦(1 : ℤ)⟧)
    (h : x ≫ ((DerivedCategory.singleFunctor D 0).map k.τ₃)⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map d ≫ y) :
    kummerComposite s hs x ≫ ((DerivedCategory.singleFunctor D 0).map k.τ₁)⟦(2 : ℤ)⟧' =
      (DerivedCategory.singleFunctor D 0).map d ≫ kummerComposite t ht y := by
  have hδ := (ShortComplex.ShortExact.singleTriangle.map hs ht k).comm₃
  change hs.singleδ ≫ ((DerivedCategory.singleFunctor D 0).map k.τ₁)⟦(1 : ℤ)⟧' =
    (DerivedCategory.singleFunctor D 0).map k.τ₃ ≫ ht.singleδ at hδ
  have hshift := (shiftFunctorAdd (DerivedCategory D) (1 : ℤ) 1).inv.naturality
    ((DerivedCategory.singleFunctor D 0).map k.τ₁)
  simp only [Functor.comp_map] at hshift
  unfold kummerComposite
  erw [Category.assoc, Category.assoc, ← hshift, ← Category.assoc (hs.singleδ⟦(1 : ℤ)⟧'),
    ← Functor.map_comp, hδ, Functor.map_comp, Category.assoc, ← Category.assoc x, h,
    Category.assoc]

lemma line_pull (L : Y.Pic) :
    mapSingleArrow (pb g) 1 (lineBundleEtaleClass Y L) ≫
        ((DerivedCategory.singleFunctor (DiagonalAb X) 0).map (pullGm g))⟦(1 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (DiagonalAb X) 0).map (pullInt g) ≫
        lineBundleEtaleClass X (Scheme.Pic.map g L) := by
  have h := integral_cohomology_site_pullback g (Scheme.Pic.toCohomologicalPicardGroup Y L)
    (pullGm g) (by
      intro U x
      erw [pullGm, Equiv.apply_symm_apply]
      rfl)
  rw [Scheme.gmCohomologyMap_toCohomologicalPicardGroup] at h
  exact h

lemma additive (Z : Scheme.{u}) (h : (sequence Z ℓ).ShortExact) (L M : Z.Pic) :
    chern Z ℓ h (L * M) = chern Z ℓ h L + chern Z ℓ h M := by
  unfold chern kummerComposite
  erw [tower_lineBundleEtaleClass_mul, Preadditive.add_comp]
  rfl

include ha in
lemma naturality (hX : (sequence X ℓ).ShortExact) (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic) :
    mapSingleArrow (pb g) 2 (chern Y ℓ hY L) ≫
        ((DerivedCategory.singleFunctor (DiagonalAb X) 0).map a)⟦(2 : ℤ)⟧' =
      (DerivedCategory.singleFunctor (DiagonalAb X) 0).map (pullInt g) ≫
        chern X ℓ hX (Scheme.Pic.map g L) := by
  let := finiteIntegralAbExt Y
  have he := FiniteExactArrow.mapSingleArrow_kummerComposite (pb g) hY
    (lineBundleEtaleClass Y L)
  refine (congrArg (· ≫ ((DerivedCategory.singleFunctor (DiagonalAb X) 0).map a)⟦(2 : ℤ)⟧') he).trans ?_
  exact boundary (hY.map_of_exact (pb g)) hX (pullSequence ℓ g a ha)
    (pullInt g) (mapSingleArrow (pb g) 1 (lineBundleEtaleClass Y L))
    (lineBundleEtaleClass X (Scheme.Pic.map g L)) (line_pull g L)

end ProEtaleChern

/-- The Kummer boundary of the Picard class is additive and natural in the scheme. -/
theorem proEtaleChern : ProEtaleChernStatement.{u} := by
  intro ℓ
  refine ⟨ProEtaleChern.additive ℓ, ?_⟩
  intro X Y g hX hY L a ha
  exact ProEtaleChern.naturality ℓ g a ha hX hY L

end Langlands.Geometry
