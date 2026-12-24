import Langlands.Ngo.Nonstandard.FieldSections
import Langlands.Ngo.Support.PointGrading
import WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective

/-! # Graded maps from the shifted unit and ordinary cohomology at a geometric point -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fieldFiber)
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K]

/-- Identify the single regular module in degree `n` with the unit shifted by `-n`. -/
def pointSectionSource (n : ℤ) :
    (DerivedCategory.singleFunctor (PointMod ℓ K) n).obj (𝟙_ (PointMod ℓ K)) ≅
      shiftedUnit ℓ K (-n) :=
  ((DerivedCategory.singleFunctors (PointMod ℓ K)).shiftIso (-n) n 0 (by omega)).symm.app
    (𝟙_ (PointMod ℓ K))

/-- Take ordinary cohomology of a shifted unit map and evaluate the
resulting map of modules at the unit section. -/
def pointSectionValue [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (n : ℤ)
    (A : DerivedCategory (PointMod ℓ K))
    (x : (gradedHom ℓ K (-n)).obj A) :
    (fieldFiber K ℓ).obj ((DerivedCategory.homologyFunctor _ n).obj A) :=
  fieldSectionValue ℓ K _ (DerivedCategory.homSingleToHomology (𝟙_ (PointMod ℓ K)) n A
    ((pointSectionSource ℓ K n).hom ≫ gradedHomHom ℓ K x))

/-- Evaluation is a natural linear isomorphism, also for unbounded complexes. -/
def PointStalkStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)]
    (n : ℤ), ∃ e : gradedHom ℓ K (-n) ≅ DerivedCategory.homologyFunctor _ n ⋙ fieldFiber K ℓ,
      ∀ (A : DerivedCategory (PointMod ℓ K)) (x : (gradedHom ℓ K (-n)).obj A),
        e.hom.app A x = pointSectionValue ℓ K n A x

end Langlands.Ngo.Support
