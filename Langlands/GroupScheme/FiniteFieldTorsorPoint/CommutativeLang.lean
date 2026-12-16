import Langlands.GroupScheme.GaloisPointDescent
import WeilConjectures.Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Lang surjectivity on geometric points of a connected commutative group scheme

Use the geometric Frobenius convention and the map appearing in twisted
conjugation. The group scheme is of finite type and may be nonaffine.
-/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

universe u

/-- Geometric Frobenius acts on points by the inverse cardinality power
on coefficients. The test scheme is affine and the target is arbitrary. -/
noncomputable def geometricFrobeniusOnPoints (k : Type u) [Field k] [Finite k]
    (G : GroupScheme (Spec (CommRingCat.of k))) :
    MulAut (G.affinePoints (CommAlgCat.of k (AlgebraicClosure k))) :=
  MulDistribMulAction.toMulEquiv _ (FiniteField.geometricFrobenius k (AlgebraicClosure k))

/-- The Lang map in the convention `h * (σ h)⁻¹` is onto the geometric points
of a connected commutative finite type group scheme over a finite field. -/
def CommutativeLangStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom] [ConnectedSpace G.X.left],
    Function.Surjective (fun h : affinePoints G.toGrp (CommAlgCat.of k (AlgebraicClosure k)) =>
      h * (geometricFrobeniusOnPoints k G.toGrp h)⁻¹)

end Langlands.GroupScheme.GaloisPoint
