import Langlands.Ngo.Support.FiberHomology
import Langlands.Ngo.Support.PointGrading
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriekShift

/-! # Evaluation between ordinary cohomology and compact homology -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
  [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (d : ℕ) [SmoothOfRelativeDimension d (toPoint X).left] (i : ℤ)

/-- Pull a scalar from the geometric point to the unit of `X`. -/
def fiberScalar (c : PadicAlgCl ℓ) : 𝟙_ (Db ℓ X.left) ⟶ 𝟙_ (Db ℓ X.left) :=
  let F := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (toPoint X)
  let e := Functor.Monoidal.εIso F
  e.hom ≫ F.map (padicAlgClUnitEndRingHom ℓ (point K) c).asHom ≫ e.inv

/-- Tensor the cohomology class with the Tate source, apply shifted smooth
purity and transpose by compact adjunction. -/
def fiberDualMap (x : cupGroup ℓ X i) : (fiberHomologyComplex ℓ X d).obj ⟶ shiftedUnit ℓ K i :=
  let := commShiftTensorLeftFamily (Profinite.padicAlgClRingObj ℓ) X.left
  let A := 𝟙_ (Db ℓ (point K).left)
  let T := boundedConstructibleTateTwist ℓ X d (2 * d)
  let R := boundedConstructibleUpperShriek ℓ (toPoint X)
  let u := boundedConstructibleSmoothPurityIso ℓ (toPoint X) d
  let a := (((curriedTensor (Db ℓ X.left)).obj T).commShiftIso i).app (𝟙_ _) ≪≫
    (shiftFunctor _ i).mapIso ((ρ_ T) ≪≫ u.symm) ≪≫ ((R.commShiftIso i).app A).symm
  let f := ((boundedConstructibleUpperShriekAdjunction ℓ (toPoint X)).homEquiv T (A⟦i⟧)).symm
    ((ρ_ T).inv ≫ T ◁ x ≫ a.hom)
  f.hom ≫ ((ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι.commShiftIso i).hom.app A

/-- Evaluate the adjoint of a cohomology class on a compact homology class. -/
def fiberDual (x : cupGroup ℓ X i) : fiberHomology ℓ X d i →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
  pointEvaluation ℓ K (fiberHomologyComplex ℓ X d) i (fiberDualMap ℓ X d i x)

/-- The pairing identifies ordinary cohomology with the full linear dual of
compact homology. Scalar multiplication on the source is written as precomposition. -/
def FiberDualityStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d (toPoint X).left] (i : ℤ),
    Function.Bijective (fiberDual ℓ X d i) ∧
    (∀ x y, fiberDual ℓ X d i (x + y) = fiberDual ℓ X d i x + fiberDual ℓ X d i y) ∧
    ∀ c x, fiberDual ℓ X d i (fiberScalar ℓ X c ≫ x) = c • fiberDual ℓ X d i x

end Langlands.Ngo.Support
