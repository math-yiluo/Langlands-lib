import Langlands.Endoscopy.Tempered.GeometricChartStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Recovering a regular Lie chart from its exponential -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The geometric centralizer of the rational group point is the specified torus. -/
def ChartRows.CentralizerAt {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (g : rationalPoints G) : Prop :=
  let b := GaloisPoint.extend F K G (rationalCoeffEquiv F G g)
  ∀ a : GeometricLie.Points K G, a * b = b * a ↔
    a ∈ (affinePointsTarget _ i (CommAlgCat.of F K)).range

open ChartRows

/-- A single exponential pair determines the same regular torus on both sides.
The Lie coordinate exponentiates to every given lift of the group element. -/
def ToralLogStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G) (g : rationalPoints G), IsLieExponential G x g →
    (∀ y : Space G, IsLieExponential G y g → x = y) ∧
    ∀ {K : Type} [Field K] [Algebra F K] [IsSepClosure F K],
      IsConnectedReductive G → ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))}
      (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i),
      letI : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
      (CentralizerAt K i g ↔ (Lie.elementCentralizer G x.toMul).IsRepresentedBy i) ∧
      (CentralizerAt K i g → LieKernel.Regular G x ∧
        ∃ v : lieKernel T.toGrp F, Lie.targetMap i F v = x.toMul ∧
          ∀ t : rationalPoints T.toGrp, rationalPoints.map i t = g →
            IsLieExponential T.toGrp (Additive.ofMul v) t)

end Langlands.Endoscopy.Tempered
