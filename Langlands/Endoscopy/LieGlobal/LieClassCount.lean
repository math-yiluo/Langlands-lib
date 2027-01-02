import Langlands.Endoscopy.LieGlobal.AdelicPoisson
import Langlands.Stabilization.Elliptic.RegularClassCount

/-! # A uniform multiplicity for adelic Lie orbits in one stable class -/

noncomputable section

open AlgebraicGeometry
open scoped QuotientGroup

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Stabilization.Elliptic

/-- One torus at the stable base computes every rational fibre. For an
elliptic torus the normalized multiplicity is a ratio of relative
Tamagawa numbers. -/
def LieClassCountStatement : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (a : Choice k G),
    IsConnectedReductive G → IsSimplyConnected a.derived →
    ∀ X : Additive (lieKernel G k),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy a.inclusion →
    let C := TorusSha a ⧸ (centreToTorusSha a).range
    Finite C ∧ ∀ b : AdelicClasses X,
      Finite (rationalFibre X b) ∧
      Nonempty (rationalFibre X b ≃ NumberFieldHasseKernel.Relative (F := k) a.inclusion) ∧
      Nonempty (rationalFibre X b ≃ AddChar C ℂ) ∧
      Nat.card (rationalFibre X b) = Nat.card C ∧
      (IsEllipticTorus a →
        (Nat.card (rationalFibre X b) : ℚ) / Nat.card (kottwitzGroup a) =
          Stabilization.Coefficient.tauOne (centreAction a) (centreAction_open a) /
            Stabilization.Coefficient.tauOne (torusAction a) (torusAction_open a))

end Langlands.Endoscopy.LieGlobal
