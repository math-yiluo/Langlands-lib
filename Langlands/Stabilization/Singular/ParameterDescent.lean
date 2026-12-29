import Langlands.Endoscopy.LocalDuality.TorusRestriction
import Langlands.Stabilization.TwistedElliptic.EndoscopicRoots

/-! # Descent of a fixed dual point from a maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open TwistedElliptic.GeometricRoot
set_option autoImplicit false
universe u

/-- A fixed character of geometric cocharacters comes from the dual centre
precisely when it kills the coroots. The lift is unique on fixed points. -/
def ParameterDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (I : GroupScheme (Spec (CommRingCat.of F)))
    (hI : IsConnectedReductive I) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (a : T.toGrp ⟶ I) (ha : IsMaximalTorus a),
    let L := AlgebraicClosure F
    let r := fixedCentreRestriction F L T ha.1 I hI a
    Function.Injective r ∧ ∀ s : fixedDual (torusAction F L T),
      (∃! κ : fixedDual (fundamentalGroupGalois F I L hI), r κ = s) ↔
        ∀ p ∈ pairs hI a, s.val (ofAdd p.2) = 1

end Langlands.Stabilization.Singular
