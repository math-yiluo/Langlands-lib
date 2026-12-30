import Langlands.Endoscopy.Tempered.KostantSplittingInvariantStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # The first factor from a rational Kostant lift modulo the center -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000 in
/-- A fixed lift of the target to the Kostant section of the derived cover,
up to a central vector, forces the first factor to be one. -/
def KostantCoverFactorStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {y : RationalLie.Space H} {x : RationalLie.Space G}
    {D : C.Diagram y x} (b : FactorChoice D), IsConnectedReductive S →
    let a := D.choice
    let d := C.pinSC
    let q := d.toSplitPinning
    ∀ (t : RootPinning q.inclusion q.rootDatum q.base) (c : q.base.support → ℤ),
      (∀ j, t.rootVector j = (c j : K) • q.pinning.rootVector j) →
      let p : SplitPinning _ := {q with pinning := t}
      IsPrincipalExpansion p c → ∀ (z : RegularCartan p) (Y : RationalLie.Space a.cover),
        IsKostantValue p z.vector (Additive.ofMul (Lie.kernelFieldExtension (K := K)
          a.cover Y.toMul)) →
        Lie.elementCentralizer S (D.z - Lie.targetMapLinear
          (a.covering ≫ a.derivedInclusion) F Y).toMul = ⊤ → b.I = 1

end Langlands.Endoscopy.Tempered
