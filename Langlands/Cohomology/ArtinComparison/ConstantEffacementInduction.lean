import Langlands.Cohomology.ArtinComparison.ConstantEffacementDiscrete
import Langlands.Cohomology.ArtinComparison.ElementaryFibration
import Langlands.Cohomology.ArtinComparison.ElementaryFibrationEffacement
import Langlands.Cohomology.ArtinComparison.SmoothComplexLocallyConnected

/-! # Induction on relative dimension for Artin effacement -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.EtalePullback (constantPullbackIso)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- For an elementary fibration over a smooth affine complex base and a finite constant
coefficient module, the ordinary higher direct images on complex points vanish above
degree one, and the direct images in degrees zero and one become constant sheaves of
finite modules étale locally on the base. -/
def ArtinElementaryFibrationRowsStatement : Prop :=
  ∀ (S X : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [Smooth S.hom] [IsAffine S.left] (f : X ⟶ S), HasRelativeCurveCompactification f.left →
    ∀ (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M],
      let C := (constantSheaf (Opens.grothendieckTopology (complexPoints X)) (ModuleCat.{0} R)).obj M
      let D := TopCat.Sheaf.pushforward (ModuleCat.{0} R) ((schemePointTopCatFunctor ℂ ℂ).map f)
      let K := ordinaryDirectImageResolution S X f R C
      (∀ i, IsZero ((D.rightDerived (i + 2)).obj C)) ∧
        HasAffineEtaleLocalTrivializations S R (K.homology 0) ∧
        HasAffineEtaleLocalTrivializations S R (K.homology 1)

/-- The degree-one case of local effacement for finite constant classical coefficients. -/
def ArtinConstantLocalEffacementDegreeOneStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsAffine X.left]
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M] (x : complexPoints X),
    ConstantLocalEffacementAt X R M 0 x

private theorem constantLocalEffacementAt_of_open
    (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (q : ℕ) (x : complexPoints X)
    (U : X.left.Opens) (hx : x.left (IsLocalRing.closedPoint ℂ) ∈ U)
    (hU : let Y := openOver ℂ X U
      letI : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
      ∀ y : complexPoints Y, ConstantLocalEffacementAt Y R M q y) :
    ConstantLocalEffacementAt X R M q x := by
  intro a
  let W : X.left.Etale := MorphismProperty.Over.mk ⊤ U.ι inferInstance
  let j : W ⟶ identityEtaleObject X.left := MorphismProperty.Over.homMk U.ι (Category.comp_id _)
  let hr := (range_subset_open_iff_closedPoint ℂ X ℂ U x).mpr hx
  let y := openPointLift ℂ X ℂ U x hr
  let w : (complexEtalePoint X x).fiber.obj W := Over.homMk y.left
    (congrArg (fun z : complexPoints X => z.left) (openPointMap_lift ℂ X ℂ U x hr))
  let Y := openOver ℂ X U
  let : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
  let Mod := ModuleCat.{0} R
  let F := (constantSheaf X.left.smallEtaleTopology Mod).obj M
  let C := (constantSheaf (Opens.grothendieckTopology (complexPoints X)) Mod).obj M
  let χ := (restrictToEtaleObject X R W).mapIso ((inverseImageConstantSheafIso X R).symm.app M) ≪≫
    (inverseImageRestrictionIso X W R).app F ≪≫
    (inverseImage Y R).mapIso ((constantPullbackIso U.ι Mod).app M) ≪≫
    (inverseImageConstantSheafIso Y R).app M
  obtain ⟨V, g, v, _, ha⟩ :=
    effacedSectionOnEtaleObject_of_constantRefinement X R C q x j w M χ hU a
  exact ⟨V, g, v, ha⟩

private theorem constantLocalEffacementAt_fixedRelativeDimension
    (hneigh : ArtinElementaryFibrationNeighborhoodStatement)
    (hrows : ArtinElementaryFibrationRowsStatement)
    (hone : ArtinConstantLocalEffacementDegreeOneStatement) (n : ℕ) :
    ∀ (X : Over (Spec (.of ℂ))) [SmoothOfRelativeDimension n X.hom] [IsAffine X.left]
      (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M] (q : ℕ) (x : complexPoints X),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := n) (f := X.hom)
      ConstantLocalEffacementAt X R M q x := by
  induction n with
  | zero =>
    intro X _ _ R _ M _ q x
    exact constantLocalEffacementAt_of_smoothOfRelativeDimension_zero R X M q x
  | succ n ih =>
    intro X _ _ R _ M _ q x
    let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := n + 1) (f := X.hom)
    cases q with
    | zero => exact hone X R M x
    | succ q =>
      obtain ⟨U, S, f, hx, hS, hdim, hf⟩ := hneigh n X x
      let : IsAffine S.left := hS
      let : SmoothOfRelativeDimension n S.hom := hdim
      let : Smooth S.hom := SmoothOfRelativeDimension.smooth (n := n) (f := S.hom)
      apply constantLocalEffacementAt_of_open X R M (q + 1) x U hx
      intro _ y
      let Y := openOver ℂ X U
      let : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))
      let C := (constantSheaf (Opens.grothendieckTopology (complexPoints Y)) (ModuleCat.{0} R)).obj M
      obtain ⟨hvan, h₀, h₁⟩ := hrows S Y f hf R M
      have hbase (G : TopologicalDerivedSections.ModuleSheaf (complexPoints S) R)
          (r : ℕ) (hG : HasAffineEtaleLocalTrivializations S R G) :
          EffacedAtComplexPoints S R (derivedSectionsOnEtaleObjects S R G (r + 1)) := by
        apply effacedAtComplexPoints_of_affine_trivializations S R G r hG
        intro W _ N _ _ z
        let B := ((complexEtaleOver S).obj W).left
        let : IsAffine B.left := inferInstanceAs (IsAffine W.left)
        let : SmoothOfRelativeDimension 0 W.hom :=
          (Etale.iff_smoothOfRelativeDimension_zero W.hom).mp W.prop
        let : SmoothOfRelativeDimension n B.hom := by
          rw [← Nat.zero_add n]
          exact inferInstanceAs (SmoothOfRelativeDimension (0 + n) (W.hom ≫ S.hom))
        exact ih B R N r z
      let K := ordinaryDirectImageResolution S Y f R C
      exact constantLocalEffacementAt_of_effacedBase S Y f R M (q + 1) y
        (effacedAtComplexPoints_pullbackSections_of_twoRows S Y f R C q hvan
          (hbase (K.homology 0) (q + 1) h₀) (hbase (K.homology 1) q h₁))

/-- The geometric neighborhood theorem, the cohomology rows, and the degree-one
case imply all positive-degree constant-coefficient effacement. -/
theorem artinConstantLocalEffacement_of_elementaryFibrations
    (hneigh : ArtinElementaryFibrationNeighborhoodStatement)
    (hrows : ArtinElementaryFibrationRowsStatement)
    (hone : ArtinConstantLocalEffacementDegreeOneStatement) :
    ArtinConstantLocalEffacementStatement := by
  intro X _ _ R _ M _ q x
  obtain ⟨U, n, hU, hx, hd⟩ :=
    exists_affineOpen_smoothOfRelativeDimension X (x.left (IsLocalRing.closedPoint ℂ))
  apply constantLocalEffacementAt_of_open X R M q x U hx
  intro _ y
  let Y := openOver ℂ X U
  let : IsAffine Y.left := hU
  let : SmoothOfRelativeDimension n Y.hom := hd
  exact constantLocalEffacementAt_fixedRelativeDimension hneigh hrows hone n Y R M q y

end Langlands.Cohomology.ArtinComparison
