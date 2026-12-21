import Langlands.Ngo.Support.HomologyPush
import Langlands.Ngo.Support.FiberDuality

/-! # Covariance of compact homology is dual to pullback -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Over a geometric point the normalized relative push on homology is precisely
that which transposes pullback in each degree of ordinary cohomology. -/
def FiberPushDualityStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X Y : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (d e : ℕ) [SmoothOfRelativeDimension d (toPoint X).left]
    [SmoothOfRelativeDimension e (toPoint Y).left] (f : X ⟶ Y)
    (v : fiberHomologyComplex ℓ X d ⟶ fiberHomologyComplex ℓ Y e),
    IsHomologyPush ℓ (comp_toPoint f) d e v ↔
      ∀ (i : ℤ) (x : cupGroup ℓ Y i),
        fiberDual ℓ X d i (cupMap ℓ i f x) =
          (fiberDual ℓ Y e i x).comp ((gradedHom ℓ K i).map v.hom).hom

end Langlands.Ngo.Support
