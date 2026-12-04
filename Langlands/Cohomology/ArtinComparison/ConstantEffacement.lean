import Langlands.Cohomology.ArtinComparison.ClassicalBaseChange
import Langlands.Cohomology.ArtinComparison.Effacement
import Langlands.Cohomology.ArtinComparison.EtaleObjectRestriction
import Langlands.Geometry.EtaleCohomologyDiagram
import Langlands.Geometry.EtaleConstantPullback

/-! # Reduction of local effacement to finite constant coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtalePullback (restriction restrictionComp constantPullbackIso siteMap)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Degree `q + 1` cohomology with constant classical coefficients is effaced
in a pointed étale neighborhood of `y`. -/
def ConstantLocalEffacementAt (Y : Over (Spec (.of ℂ))) [LocallyOfFiniteType Y.hom]
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (q : ℕ) (y : complexPoints Y) : Prop :=
  let C := (constantSheaf (Opens.grothendieckTopology (complexPoints Y)) (ModuleCat.{0} R)).obj M
  ∀ a : ((sectionsOnEtaleObject Y R (identityEtaleObject Y.left)).rightDerived (q + 1)).obj C,
    ∃ (V : Y.left.Etale) (h : V ⟶ identityEtaleObject Y.left)
      (_v : (complexEtalePoint Y y).fiber.obj V),
      (NatTrans.rightDerived (sectionsOnEtaleObjectMap Y R h) (q + 1)).app C a = 0

/-- Local effacement for finite constant classical coefficients on smooth affine schemes. -/
def ArtinConstantLocalEffacementStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [IsAffine Y.left]
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M]
    (q : ℕ) (y : complexPoints Y), ConstantLocalEffacementAt Y R M q y

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R

private def restrictTrivialization (F : ModuleSheaf X.left R)
    {V W : X.left.Etale} (f : V ⟶ W) (M : Mod)
    (e : (restriction W.hom Mod).obj F ≅ (constantSheaf W.left.smallEtaleTopology Mod).obj M) :
    (restriction V.hom Mod).obj F ≅ (constantSheaf V.left.smallEtaleTopology Mod).obj M :=
  ((Langlands.Geometry.EtalePullback.restrictionCongr R (MorphismProperty.Over.w f).symm ≪≫
      (restrictionComp W.hom Mod f.left).symm).app F) ≪≫
    (restriction f.left Mod).mapIso e ≪≫ (constantPullbackIso f.left Mod).app M

private theorem affineTrivializationAt (F : ModuleSheaf X.left R)
    (hF : IsFiniteLocallyConstantEtaleSheaf F)
    (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U) :
    ∃ (W : X.left.Etale) (g : W ⟶ U) (w : (complexEtalePoint X x).fiber.obj W) (M : Mod),
      (complexEtalePoint X x).fiber.map g w = z ∧ IsAffine W.left ∧ Finite M ∧
      Nonempty ((restriction W.hom Mod).obj F ≅ (constantSheaf W.left.smallEtaleTopology Mod).obj M) := by
  let p := complexEtalePoint X x
  obtain ⟨T, M, ⟨t, ht⟩, hM, ⟨e⟩⟩ := hF (x.left (default : Spec (.of ℂ)))
  obtain ⟨b, hb, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed T.hom x.left t ht
  have hz : z.left ≫ U.hom = x.left := Over.w z
  let Q : X.left.Etale := MorphismProperty.Over.mk ⊤
    (pullback.fst U.hom T.hom ≫ U.hom) inferInstance
  let a₁ : Q ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom T.hom) rfl
  let a₂ : Q ⟶ T := MorphismProperty.Over.homMk (pullback.snd U.hom T.hom) pullback.condition.symm
  let c := pullback.lift z.left b (hz.trans hb.symm)
  have hc : c ≫ pullback.fst U.hom T.hom = z.left := pullback.lift_fst _ _ _
  let q : p.fiber.obj Q := Over.homMk c (by
    change c ≫ (pullback.fst U.hom T.hom ≫ U.hom) = x.left
    rw [← Category.assoc, hc, hz])
  have hq : p.fiber.map a₁ q = z := Over.OverMorphism.ext hc
  obtain ⟨W, f, w, hW, hw⟩ := exists_affineEtaleRefinement X x Q q
  refine ⟨W, f ≫ a₁, w, M, ?_, hW, hM, ⟨restrictTrivialization X R F (f ≫ a₂) M e⟩⟩
  rw [p.fiber.map_comp]
  change p.fiber.map a₁ (p.fiber.map f w) = z
  rw [hw, hq]

/-- Classical coefficients which become finite constant on pointed affine étale refinements. -/
def HasAffineEtaleLocalTrivializations
    (G : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) : Prop :=
  ∀ (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U),
    ∃ (W : X.left.Etale) (g : W ⟶ U) (w : (complexEtalePoint X x).fiber.obj W) (M : Mod),
      (complexEtalePoint X x).fiber.map g w = z ∧ IsAffine W.left ∧ Finite M ∧
      Nonempty ((restrictToEtaleObject X R W).obj G ≅
        (constantSheaf (Opens.grothendieckTopology ((classicalSiteMap X).obj W).left) Mod).obj M)

/-- The analytification of finite locally constant étale coefficients has pointed
classical trivializations on affine étale refinements. -/
theorem affineEtaleLocalTrivializations_inverseImage (F : ModuleSheaf X.left R)
    (hF : IsFiniteLocallyConstantEtaleSheaf F) :
    HasAffineEtaleLocalTrivializations X R ((inverseImage X R).obj F) := by
  intro x U z
  obtain ⟨W, g, w, M, hw, hW, hM, ⟨e⟩⟩ := affineTrivializationAt X R F hF x U z
  let Y := ((complexEtaleOver X).obj W).left
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (W.hom ≫ X.hom))
  exact ⟨W, g, w, M, hw, hW, hM, ⟨(inverseImageRestrictionIso X W R).app F ≪≫
    (inverseImage Y R).mapIso e ≪≫ (inverseImageConstantSheafIso Y R).app M⟩⟩

/-- Local effacement after a pointed refinement carrying constant coefficients
gives effacement of the original section. -/
theorem effacedSectionOnEtaleObject_of_constantRefinement
    (G : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ)
    (x : complexPoints X) {U W : X.left.Etale} (g : W ⟶ U)
    (w : (complexEtalePoint X x).fiber.obj W) (M : Mod)
    (χ : (restrictToEtaleObject X R W).obj G ≅
      (constantSheaf (Opens.grothendieckTopology ((classicalSiteMap X).obj W).left) Mod).obj M)
    (heff : let Y := ((complexEtaleOver X).obj W).left
      letI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (W.hom ≫ X.hom))
      ∀ y : complexPoints Y, ConstantLocalEffacementAt Y R M q y)
    (a : ((sectionsOnEtaleObject X R U).rightDerived (q + 1)).obj G) :
    ∃ (V : X.left.Etale) (h : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V),
      (complexEtalePoint X x).fiber.map h v = (complexEtalePoint X x).fiber.map g w ∧
        (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R h) (q + 1)).app G a = 0 := by
  let p := complexEtalePoint X x
  let Y := ((complexEtaleOver X).obj W).left
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (W.hom ≫ X.hom))
  have hw0 : w.left ≫ W.hom = x.left := Over.w w
  let y : complexPoints Y := Over.homMk w.left (by
    change w.left ≫ (W.hom ≫ X.hom) = (Langlands.AlgebraicGeometry.PointTopology.ringTest ℂ ℂ).hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ X.hom) hw0).trans (Over.w x)))
  let E := siteMap W.hom
  let I := identityEtaleObject Y.left
  let j : E.obj I ⟶ W := MorphismProperty.Over.homMk (𝟙 W.left) rfl
  let H (V : Y.left.Etale) := (sectionsOnEtaleObject Y R V).rightDerived (q + 1)
  let k (V : Y.left.Etale) := (higherSectionsOnEtaleObjectRestrictionIso X W R V (q + 1)).app G
  let b := (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R (j ≫ g)) (q + 1)).app G a
  obtain ⟨V, f, v, hv⟩ := heff y ((H I).map χ.hom ((k I).hom b))
  have hV : v.left ≫ V.hom = w.left := Over.w v
  let v' : p.fiber.obj (E.obj V) := Over.homMk v.left (by
    change v.left ≫ (V.hom ≫ W.hom) = x.left
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ W.hom) hV).trans hw0))
  have hleft : f.left = V.hom := (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f)
  refine ⟨E.obj V, E.map f ≫ (j ≫ g), v', ?_, ?_⟩
  · rw [p.fiber.map_comp]
    change p.fiber.map (j ≫ g) (p.fiber.map (E.map f) v') = p.fiber.map g w
    rw [p.fiber.map_comp]
    change p.fiber.map g (p.fiber.map j (p.fiber.map (E.map f) v')) = p.fiber.map g w
    have hj : p.fiber.map j (p.fiber.map (E.map f) v') = w := by
      apply Over.OverMorphism.ext
      change (v.left ≫ f.left) ≫ 𝟙 W.left = w.left
      exact (Category.comp_id _).trans ((congrArg (fun m => v.left ≫ m) hleft).trans hV)
    rw [hj]
  · have hs := ConcreteCategory.congr_hom
      (congr_app (higherSectionsOnEtaleObjectRestrictionIso_spatial X W R f (q + 1)) G) b
    have hn := ConcreteCategory.congr_hom
      ((NatTrans.rightDerived (sectionsOnEtaleObjectMap Y R f) (q + 1)).naturality χ.hom)
      ((k I).hom b)
    have he : (H V).map χ.hom ((k V).hom
        ((NatTrans.rightDerived (sectionsOnEtaleObjectMap X R (E.map f)) (q + 1)).app G b)) = 0 :=
      (congrArg (fun t => (H V).map χ.hom t) hs).trans (hn.symm.trans hv)
    have hz' : (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R (E.map f)) (q + 1)).app G b = 0 := by
      apply (ModuleCat.mono_iff_injective ((k V).hom ≫ (H V).map χ.hom)).mp inferInstance
      simp only [ModuleCat.comp_apply, map_zero]
      exact he
    change (NatTrans.rightDerived (sectionsOnEtaleObjectMap X R (E.map f ≫ (j ≫ g))) (q + 1)).app G a = 0
    rw [sectionsOnEtaleObjectMap_comp X R, NatTrans.rightDerived_comp, NatTrans.comp_app]
    exact hz'

/-- Effacement for finite constant coefficients on affine refinements gives effacement
for any classical sheaf with those trivializations. -/
theorem effacedAtComplexPoints_of_affine_trivializations
    (G : TopologicalDerivedSections.ModuleSheaf (complexPoints X) R) (q : ℕ)
    (htriv : HasAffineEtaleLocalTrivializations X R G)
    (hconst : ∀ (W : X.left.Etale) [IsAffine W.left] (M : Mod) [Finite M],
      let Y := ((complexEtaleOver X).obj W).left
      letI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (W.hom ≫ X.hom))
      ∀ y : complexPoints Y, ConstantLocalEffacementAt Y R M q y) :
    EffacedAtComplexPoints X R (derivedSectionsOnEtaleObjects X R G (q + 1)) := by
  intro x U z a
  obtain ⟨W, g, w, M, hw, hW, hM, ⟨χ⟩⟩ := htriv x U z
  have : IsAffine W.left := hW
  have : Finite M := hM
  obtain ⟨V, h, v, hv, ha⟩ :=
    effacedSectionOnEtaleObject_of_constantRefinement X R G q x g w M χ (hconst W M) a
  exact ⟨V, h, v, hv.trans hw, ha⟩

/-- For Artin's local vanishing it suffices to efface cohomology with finite
constant coefficients on the complex points of smooth affine schemes. -/
theorem artinEtaleLocalEffacement_of_constant (heff : ArtinConstantLocalEffacementStatement) :
    ArtinEtaleLocalEffacementStatement := by
  intro X _ _ R _ F hF q x U _ z a
  let G := (inverseImage X R).obj F
  have h := effacedAtComplexPoints_of_affine_trivializations X R G q
    (affineEtaleLocalTrivializations_inverseImage X R F hF) (by
      intro W _ M _
      dsimp only
      intro y
      let Y := ((complexEtaleOver X).obj W).left
      have : IsAffine Y.left := inferInstanceAs (IsAffine W.left)
      have : Smooth Y.hom := inferInstanceAs (Smooth (W.hom ≫ X.hom))
      exact heff Y R M q y)
  exact h x U z a

end Langlands.Cohomology.ArtinComparison
