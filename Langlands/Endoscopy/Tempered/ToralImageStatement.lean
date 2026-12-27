import Langlands.Endoscopy.Tempered.GeometricChartStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # Exponentiating the torus coordinates of an ordinary endoscopic image -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The rational torus coordinate of a group point exponentiates the
coordinate specified by the regular Lie chart. -/
def ChartRows.TorusPair {F : Type} [Field F] [TopologicalSpace F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {x : Space G} (X : RegularChart x) (t : rationalPoints X.T.toGrp) (g : rationalPoints G) : Prop :=
  letI : IsAffineHom X.T.toGrp.X.hom := X.maximal.2.1.isAffineHom
  IsLieExponential X.T.toGrp (Additive.ofMul X.t) t ∧ rationalPoints.map X.i t = g

open ChartRows

/-- A regular exponential pair has the same geometric centralizer torus.
For an ordinary Lie diagram the three rational torus coordinates exponentiate
compatibly, giving an image for the inner twist. -/
def ToralImageStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    (∀ (x : Space G) (g : rationalPoints G), IsLieExponential G x g → ∀ X : RegularChart x,
      (∃ t, TorusPair X t g) ∧
      (∀ a : GeometricLie.Points (SeparableClosure F) G,
        a * twistRationalMap F G g = twistRationalMap F G g * a ↔
          a ∈ (affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F (SeparableClosure F))).range) ∧
      IsStronglyRegularPoint F (SeparableClosure F) (rationalCoeffEquiv F G g)) ∧
    ∀ {K : Type} [Field K] [Algebra F K]
      {S H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
      [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom], IsConnectedReductive H →
      ∀ (C : OrdinaryContext K G S H) {y : Space H} {x : Space G} (d : C.Diagram y x)
      (h : rationalPoints H) (g : rationalPoints G),
      IsLieExponential H y h → IsLieExponential G x g →
      (∃ (t : rationalPoints d.X.T.toGrp) (u : rationalPoints d.target.Y.T.toGrp)
          (v : rationalPoints d.target.Z.T.toGrp),
        TorusPair d.X t g ∧ TorusPair d.target.Y u h ∧
        TorusPair d.target.Z v (rationalPoints.map d.target.Z.i v) ∧
        rationalPoints.map (CommGroupScheme.groupHom d.b.hom) t = v ∧
        rationalPoints.map (CommGroupScheme.groupHom d.target.a.hom) u = v ∧
        IsLieExponential S d.z (rationalPoints.map d.target.Z.i v)) ∧
      IsImage C.pinS C.pinH C.ell.toAddMonoidHom C.twist
        (rationalCoeffEquiv F H h) (rationalCoeffEquiv F G g)

end Langlands.Endoscopy.Tempered
