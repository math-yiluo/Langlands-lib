import Langlands.Stabilization.Descent.DescentSimple
import Langlands.GroupScheme.Rational.TitsNormalizer

/-! # Marked points of the intrinsic simple root groups -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme DescentSimple

universe u
namespace DescentMarks

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] (P : SplitPinning H)

/-- Evaluate the additive root homomorphism with prescribed differential at one. -/
def mark (i : P.base.support) : rationalPoints H :=
  (P.normalizedSimpleRootParametrizations i).unitPoint

/-- The intrinsic root subgroup on points of the base field. -/
def rootGroup (i : P.base.support) : Subgroup (rationalPoints H) :=
  (RelativeRoot.subgroup P.inclusion (P.rootDatum.root i)).carrier (Over.mk (𝟙 _))

end DescentMarks

open DescentMarks

/-- Simple root vectors supply the marked points for normalization.
Their torus orbits are exactly the punctured simple root groups. -/
def DescentMarksStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (P : SplitPinning H),
    Marks P (mark P) ∧ ∀ (i : P.base.support) (y : rationalPoints H),
      (∃ t, act P t (mark P i) = y) ↔ y ∈ rootGroup P i ∧ y ≠ 1

end Langlands.Stabilization.Descent
