import Langlands.Geometry.Perverse.IntegralSupport
import Langlands.Geometry.Perverse.MiddleDuality
import WeilConjectures.WeilSheaf.SmoothPurityUnitBaseChangeGeometricFiber

/-! # The middle bounds on the geometric fibre over a finite field -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Pullback to the geometric fibre is conservative, commutes with Verdier
duality on objects and preserves and reflects both middle perverse bounds. -/
def GeometricBoundsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
    letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
    let P := pull ℓ X.hom.geometricFiberProj
    P.ReflectsIsomorphisms ∧
    ∀ K : Db ℓ X.left,
      Nonempty (P.obj (verdierDual ℓ (X := X) K) ≅
        verdierDual ℓ (X := geometricFiberOver X) (P.obj K)) ∧
      ∀ n : ℤ,
        (le ℓ X.left n K ↔ le ℓ (geometricFiberOver X).left n (P.obj K)) ∧
        (ge ℓ X.left n K ↔ ge ℓ (geometricFiberOver X).left n (P.obj K))

end Langlands.Geometry.Perverse
