import Langlands.Stabilization.Singular.CentralizerRoots
import Langlands.Stabilization.Singular.CentralizerTorus
import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots

/-! # Geometric root and coroot pairs in the full centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme TwistedElliptic TwistedElliptic.GeometricRoot
set_option autoImplicit false
universe u

/-- Test a geometric character at the base change of a rational torus point. -/
def IsTrivialAtPoint {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (t : rationalPoints T.toGrp) (χ : Ch T) : Prop :=
  let b := toAlgebraicClosure F
  let y := (baseChangeBasePointsEquiv b T.toGrp).symm (toUnit (Over.mk b) ≫ t)
  Lie.characterValue (A := AlgebraicClosure F) χ (toUnit _ ≫ y) = 1

/-- At a common maximal torus the full connected reductive centralizer
retains exactly the geometric pairs whose roots take value one. -/
def CentralizerPairsStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F]
    (G I : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (hI : IsConnectedReductive I) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (t : rationalPoints T.toGrp) (c : I ⟶ G) (a : T.toGrp ⟶ I),
    IsMaximalTorus i → (G.pointCentralizer (rationalPoints.map i t)).IsRepresentedBy c →
    IsClosedSubgroup c → a ≫ c = i →
    IsMaximalTorus a ∧ ∀ p, p ∈ pairs hI a ↔ p ∈ pairs hG i ∧ IsTrivialAtPoint t p.1

end Langlands.Stabilization.Singular
