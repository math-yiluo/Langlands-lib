import Langlands.Endoscopy.Tempered.ToralImageStatement
import Langlands.Endoscopy.Tempered.StableDiscriminantStatement
import Langlands.Endoscopy.TransferFactor.InvariantUniqueness

/-! # The fourth transfer factor on an exponential diagram -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Weighted Weighted.RationalLie LieTrace TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- Torus points for the transfer factors, with the conjugator specified by
the Lie diagram and the fourth factor in the Lie normalization. -/
structure ChartRows.FactorPoints {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}
    (d : C.Diagram y x) (h : rationalPoints H) (g : rationalPoints G) where
  p : Lie.AffinePoints d.target.Y.T.toGrp F
  v : rationalPoints d.target.Z.T.toGrp
  point : affinePointsTarget _ d.target.Y.i (CommAlgCat.of F F) p = rationalCoeffEquiv F H h
  image : pointImage d.target.a.hom p = rationalCoeffEquiv F d.target.Z.T.toGrp v
  exponential :
    letI : IsAffineHom d.target.Z.T.toGrp.X.hom := d.target.Z.maximal.2.1.isAffineHom
    IsLieExponential d.target.Z.T.toGrp (Additive.ofMul d.target.Z.t) v
  inner : coverPoints F K C.sc d.lift * C.twist (GaloisPoint.extend F K G (rationalCoeffEquiv F G g)) *
      (coverPoints F K C.sc d.lift)⁻¹ =
    affinePointsTarget _ d.target.Z.i (CommAlgCat.of F K)
      (GaloisPoint.extend F K _ (pointImage d.target.a.hom p))
  centralizer : CentralizerLeTorus F K d.choice (pointImage d.target.a.hom p)
  fourth : deltaIVOf K (LocalField.residueNormalizedAbsoluteValue F) d.target.Z.i
      d.target.Y.i d.target.a.hom p = lieDiscriminantFactor F x / lieDiscriminantFactor F y

/-- Regular Lie diagrams with exponential pairs on the two sides admit
compatible transfer factor points. -/
def DiagramDiscriminantStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → ∀ {y : Space H} {x : Space G} (d : C.Diagram y x)
      (h : rationalPoints H) (g : rationalPoints G),
      IsLieExponential H y h → IsLieExponential G x g → Nonempty (ChartRows.FactorPoints d h g)

end Langlands.Endoscopy.Tempered
