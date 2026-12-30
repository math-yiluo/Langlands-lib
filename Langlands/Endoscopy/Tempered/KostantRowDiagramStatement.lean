import Langlands.Endoscopy.Tempered.KostantCoverLiftStatement
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Direct ordinary diagrams with a projected Kostant target -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted TransferFactor
open LieKernel LieTrace LieTrace.OrdinaryContext
open scoped _root_.CategoryTheory.MonObj RationalLie GeometricLie

private local instance affineBaseChange {F K : Type} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000 in
/-- One matching pair suffices to realize every ordinary row by a direct
  diagram at a projected Kostant value up to a central shift. -/
def KostantRowDiagramStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G G H} {E : OrdinaryData G H},
    OrdinaryGeometry C E → (∀ g, C.twist g = g) → C.CarriesRoots →
    ∀ {y₀ : RationalLie.Space H} {x₀ : RationalLie.Space G}, E.image y₀ x₀ →
    ∀ {y : RationalLie.Space H}, y ∈ E.rows →
    ∀ Q : GaloisPinningData F K C.sc.cover, IsRationalSplitting Q →
      ∃ (x : RationalLie.Space G) (D : C.Diagram y x) (_ : FactorChoice D)
        (z : RegularCartan Q.toSplitPinning) (Y : RationalLie.Space C.sc.cover),
        D.z = x ∧ D.lift = 1 ∧ E.image y x ∧
        IsKostantValue Q.toSplitPinning z.vector
          (Additive.ofMul (Lie.kernelFieldExtension (K := K) C.sc.cover Y.toMul)) ∧
        Lie.elementCentralizer G
          (x - Lie.targetMapLinear (C.sc.covering ≫ C.sc.derivedInclusion) F Y).toMul = ⊤

end Langlands.Endoscopy.Tempered
