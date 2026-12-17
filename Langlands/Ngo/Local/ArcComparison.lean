import Langlands.Ngo.Local.CameralNormalization
import Langlands.GroupScheme.FixedWeil.BaseChange

/-! # Restriction of a toral comparison to a geometric arc -/

set_option autoImplicit false
noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)

/-- Pullback of a commutative group on the toral quotient along the arc. -/
abbrev arcGroup (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P)))) :
    CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))) :=
  letI := a.toRingHom.toAlgebra
  (CommGroupScheme.baseChange (Spec.algebraMap (toralInvariants K P) (PowerSeries K))).obj J

variable {J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P)))}
  (j : affinePointFunctor J.toGrp ⟶
    FixedWeil.pointFunctor (toralInvariantAction K P) (characterAction P))

/-- Pullback of the comparison to the fixed Weil functor of the cameral algebra. -/
def arcComparison : affinePointFunctor (arcGroup a J).toGrp ⟶
    FixedWeil.pointFunctor (cameralAction a) (characterAction P) := by
  letI := a.toRingHom.toAlgebra
  exact FixedWeil.baseComparison (PowerSeries K) (toralInvariantAction K P) (characterAction P) j

/-- A comparison invertible off the discriminant is invertible on the generic
fibre of every arc meeting that open. -/
theorem isIso_arcComparison [Finite ι] (ha : a (rootDiscriminant K P) ≠ 0)
    (hj : ∀ (A : Type u) [CommRing A] [Algebra (toralInvariants K P) A],
      IsUnit (algebraMap (toralInvariants K P) A (rootDiscriminant K P)) →
      IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (toralInvariants K P) A) j)) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K))
      (arcComparison a j)) := by
  let _ := a.toRingHom.toAlgebra
  apply FixedWeil.isIso_baseComparison (PowerSeries K) (toralInvariantAction K P)
    (characterAction P) j (LaurentSeries K)
  let _ : Algebra (toralInvariants K P) (LaurentSeries K) :=
    Algebra.compHom (LaurentSeries K) (algebraMap (toralInvariants K P) (PowerSeries K))
  apply hj
  change IsUnit (algebraMap (PowerSeries K) (LaurentSeries K) (a (rootDiscriminant K P)))
  exact isUnit_iff_ne_zero.mpr fun h =>
    ha (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))

end Langlands.Ngo.Local
