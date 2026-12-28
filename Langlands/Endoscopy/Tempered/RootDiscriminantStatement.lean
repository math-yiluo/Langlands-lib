import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.GroupScheme.GaloisPointRational

/-! # The group discriminant on a rational maximal torus -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TransferFactor Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

/-- On a regular torus point, the quotient determinant has one factor `1 - α(t)`
for every geometric root. Its normalized square root agrees with the
Langlands–Shelstad Weyl discriminant. -/
def RootDiscriminantStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G),
    IsMaximalTorus i → ∀ t : rationalPoints T.toGrp,
    let ev := pointValues F K T (rationalCoeffEquiv F T.toGrp t)
    let op := (conjugation G (rationalPoints.map i t)).toLinearEquiv
    (∀ α ∈ rootFinset K i, rootValue ev α ≠ 1) →
      algebraMap F K (twistedDiscriminant F op) = ∏ α ∈ rootFinset K i, (1 - rootValue ev α) ∧
      weylDiscriminant (LocalField.residueNormalizedAbsoluteValue F) (rootFinset K i) ev =
        twistedDiscriminantFactor F op

end Langlands.Endoscopy.Tempered
