import Langlands.Endoscopy.Tempered.KostantCoverIncidentStatement

/-! # A projected Kostant point in each regular stable class -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000 in
/-- After stable conjugacy, the noncentral part lifts to a rational point on
  the Kostant section of the simply connected derived cover. -/
def KostantCoverLiftStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (a : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
    (d : GaloisPinningData F K a.cover), IsConnectedReductive G → IsRationalSplitting d →
    ∀ x : RationalLie.Space G, RationalLie.RegularTorus x →
      ∃ x' ∈ LieKernel.stable G K x, ∃ (z : RegularCartan d.toSplitPinning)
        (Y : RationalLie.Space a.cover),
        IsKostantValue d.toSplitPinning z.vector
          (Additive.ofMul (Lie.kernelFieldExtension (K := K) a.cover Y.toMul)) ∧
        Lie.elementCentralizer G
          (x' - Lie.targetMapLinear (a.covering ≫ a.derivedInclusion) F Y).toMul = ⊤

end Langlands.Endoscopy.Tempered
