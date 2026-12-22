import Langlands.Stabilization.Singular.RelativeCentre
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity

/-! # Comparing the relative dual centres for a square of character modules -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A commutative square of character modules identifies the relative modules,
the invariant linear forms test for ellipticity, and the classes admitting the
required lifts over the local fields. -/
def RelativeTransportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (P I J G : GroupScheme (Spec (CommRingCat.of F)))
    (hP : IsConnectedReductive P) (hI : IsConnectedReductive I)
    (hJ : IsConnectedReductive J) (hG : IsConnectedReductive G) (j : P ⟶ J) (i : I ⟶ G)
    (L : (centreAction hP).Equiv (centreAction hI))
    (R : (centreAction hJ).Equiv (centreAction hG)),
    (∀ x, R (fundamentalGroupMap F (AlgebraicClosure F) P J hP hJ j x) =
      fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i (L x)) →
    (IsElliptic hP hJ j ↔ IsElliptic hI hG i) ∧
    ∃ (r : (relativeAction hP hJ j).Equiv (relativeAction hI hG i))
      (e : kottwitzGroup hI hG i ≃* kottwitzGroup hP hJ j),
      (∀ x, (r x).val = L x.val) ∧
      (∀ (Δ : Type) [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F))
        (κ : fixedDual (relativeAction hI hG i)),
        fixedDualPullback r.toIntertwiningMap κ ∈ liftableAt hP hJ j d ↔
          κ ∈ liftableAt hI hG i d) ∧
      ∀ κ, (e κ).val = fixedDualPullback r.toIntertwiningMap κ.val

end Langlands.Stabilization.Singular
