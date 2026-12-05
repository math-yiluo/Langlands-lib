import Langlands.Cohomology.ArtinComparison.ElementaryFibration
import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-! # Local triviality and fibre cohomology of elementary fibrations on complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- For a morphism `f : X → S` of complex schemes with a relative curve compactification
over a smooth base, the map `f(ℂ)` of complex points is a locally trivial fibration: every
complex point of `S` has an open neighbourhood `V` over which `f(ℂ)` is homeomorphic,
over `V`, to the projection `V × F → V` for some topological space `F`. -/
def ElementaryFibrationLocalTrivialityStatement : Prop :=
  ∀ (S X : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [Smooth S.hom] (f : X ⟶ S), HasRelativeCurveCompactification f.left →
    ∀ s : complexPoints S, ∃ V : Set (complexPoints S), IsOpen V ∧ s ∈ V ∧
      ∃ (F : Type) (_ : TopologicalSpace F),
        IsHomeomorphicTrivialFiberBundle F
          (V.restrictPreimage ((schemePointTopCatFunctor ℂ ℂ).map f))

/-- A complex scheme that is the complement of a nonempty finite étale closed subscheme in
a smooth proper geometrically irreducible curve has, for every finite coefficient module,
constant-coefficient ordinary cohomology on its complex points vanishing in degrees at
least two and finite in degrees zero and one. -/
def PuncturedCurveCohomologyStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [LocallyOfFiniteType Y.hom],
    HasRelativeCurveCompactification Y.hom →
    ∀ (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M],
      let C := (constantSheaf (Opens.grothendieckTopology (complexPoints Y))
        (ModuleCat.{0} R)).obj M
      (∀ i, IsZero ((TopologicalDerivedSections.ordinaryCohomology (complexPoints Y) R
          (i + 2)).obj C)) ∧
        Finite ((TopologicalDerivedSections.ordinaryCohomology (complexPoints Y) R 0).obj C) ∧
        Finite ((TopologicalDerivedSections.ordinaryCohomology (complexPoints Y) R 1).obj C)

end Langlands.Cohomology.ArtinComparison
