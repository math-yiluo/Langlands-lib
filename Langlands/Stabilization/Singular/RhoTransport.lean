import Langlands.Stabilization.Singular.RhoSign
import Langlands.GroupScheme.Reductive.PinningFieldBaseChange
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Transport of the geometric central sign character -/

namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The central sign characters for two pinnings agree at corresponding central
points under isomorphism, also after arbitrary extension of the field. -/
def RhoTransportStatement : Prop :=
  (∀ {K : Type} [Field K] [CharZero K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (E : G ≅ H)
    (χ : Subgroup.center (rationalPoints G) →* ℤˣ) (ψ : Subgroup.center (rationalPoints H) →* ℤˣ),
    IsRhoSign p χ → IsRhoSign q ψ →
    ∀ (z : Subgroup.center (rationalPoints G)) (y : Subgroup.center (rationalPoints H)),
      rationalPoints.map E.hom z.val = y.val → χ z = ψ y) ∧
  ∀ {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of k))} {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (p : SplitPinning G) (q : SplitPinning H)
    (E : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅ H)
    (χ : Subgroup.center (rationalPoints G) →* ℤˣ) (ψ : Subgroup.center (rationalPoints H) →* ℤˣ),
    IsRhoSign p χ → IsRhoSign q ψ →
    ∀ (z : Subgroup.center (rationalPoints G)) (y : Subgroup.center (rationalPoints H)),
      rationalPoints.map E.hom (baseChangeBasePoint (algebraBaseMap k K) G z.val) = y.val →
        χ z = ψ y

end Langlands.Stabilization.Singular
