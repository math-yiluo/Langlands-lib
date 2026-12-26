import Langlands.GroupScheme.Reductive.IntegralWeylVector
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupScheme.Rational.Characters

/-! # The sign character on the geometric center of a simply connected group -/

noncomputable section

namespace Langlands.Stabilization.Singular

open CategoryTheory AlgebraicGeometry GroupScheme IntegralWeylVector
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- On each central point the cast sign is the value of the integral Weyl vector
on a lift of that point to the pinned torus. -/
def IsRhoSign {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    (χ : Subgroup.center (rationalPoints G) →* ℤˣ) : Prop :=
  ∃ h : p.rootDatum.corootSpan ℤ = ⊤,
    ∀ z : Subgroup.center (rationalPoints G), ∃ t : rationalPoints p.torus.toGrp,
      rationalPoints.map p.inclusion t = z.val ∧
        rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
          (rho p.rootDatum p.base h)) t = Units.map (Int.castRingHom K).toMonoidHom (χ z)

/-- The restriction of the half-sum of positive roots gives a unique sign character
for a fixed pinning. It is trivial when the root system is empty. -/
def RhoSignStatement : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom],
    IsSimplyConnected G → ∀ p : SplitPinning G,
    (∃! χ, IsRhoSign p χ) ∧ (IsEmpty p.rootIndex → IsRhoSign p 1)

end Langlands.Stabilization.Singular
