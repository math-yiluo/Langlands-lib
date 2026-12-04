import Langlands.Cohomology.ArtinComparison.GeometricReduction
import Langlands.Cohomology.ArtinComparison.LocalSystemTrivialization

/-! # Topological cohomology rows of elementary fibrations -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For an elementary fibration over a smooth affine complex base and a finite constant
coefficient module, the ordinary higher direct images on complex points vanish above
degree one, and the direct images in degrees zero and one are finite locally constant
sheaves of modules on the complex points of the base. -/
def ArtinElementaryFibrationLocalSystemRowsStatement : Prop :=
  ∀ (S X : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [Smooth S.hom] [IsAffine S.left] (f : X ⟶ S), HasRelativeCurveCompactification f.left →
    ∀ (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M],
      let C := (constantSheaf (Opens.grothendieckTopology (complexPoints X)) (ModuleCat.{0} R)).obj M
      let D := TopCat.Sheaf.pushforward (ModuleCat.{0} R) ((schemePointTopCatFunctor ℂ ℂ).map f)
      let K := ordinaryDirectImageResolution S X f R C
      (∀ i, IsZero ((D.rightDerived (i + 2)).obj C)) ∧
        TopCat.Sheaf.IsFiniteLocallyConstant (K.homology 0) ∧
        TopCat.Sheaf.IsFiniteLocallyConstant (K.homology 1)

/-- Given the algebraization of finite covering spaces, the topological cohomology rows
of elementary fibrations give the rows with étale local trivializations. -/
theorem artinElementaryFibrationRows_of_localSystemRows (hRE : AffineRiemannExistenceStatement)
    (h : ArtinElementaryFibrationLocalSystemRowsStatement) :
    ArtinElementaryFibrationRowsStatement := by
  intro S X _ _ _ _ f hf R _ M _
  exact ⟨(h S X f hf R M).1,
    hasAffineEtaleLocalTrivializations_of_isFiniteLocallyConstant hRE S R _ (h S X f hf R M).2.1,
    hasAffineEtaleLocalTrivializations_of_isFiniteLocallyConstant hRE S R _ (h S X f hf R M).2.2⟩

/-- The geometric inputs of the smooth Artin comparison with topological cohomology
rows: pointed Zariski neighborhoods that are elementary fibrations over smooth affine
bases, the classical cohomology rows of an elementary fibration over a smooth affine
base with finite constant coefficients, stated as vanishing above degree one and
finite local constancy in degrees zero and one, and the algebraization of finite
covering spaces of the complex points of smooth affine complex schemes. -/
def ArtinComparisonLocalSystemInputsStatement : Prop :=
  ArtinElementaryFibrationNeighborhoodStatement ∧
    ArtinElementaryFibrationLocalSystemRowsStatement ∧ AffineRiemannExistenceStatement

/-- The geometric inputs with topological cohomology rows imply the Artin comparison
between étale and classical cohomology of finite locally constant étale module sheaves
on smooth quasi-compact complex schemes. -/
theorem artinCohomologyComparison_of_localSystemInputs
    (h : ArtinComparisonLocalSystemInputsStatement) : ArtinCohomologyComparisonStatement :=
  artinCohomologyComparison_of_geometricInputs
    ⟨h.1, artinElementaryFibrationRows_of_localSystemRows h.2.2 h.2.1, h.2.2⟩

end Langlands.Cohomology.ArtinComparison
