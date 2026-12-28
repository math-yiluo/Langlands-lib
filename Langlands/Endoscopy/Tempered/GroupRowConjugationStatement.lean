import Langlands.Endoscopy.Tempered.OrdinarySourceFiberStatement
import Langlands.Endoscopy.Tempered.OrderedStableFibersStatement
import Langlands.Endoscopy.Tempered.QuasiSplitRowsStatement

/-! # Changing the endoscopic representative in an ordinary group row -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace KernelRows ChartRows TraceFormula
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i j k

/-- Moving a logarithm by rational conjugation preserves the Lie row locus,
the weighted matching row and every projected stable row. -/
def GroupRowConjugationStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H} {W : Type} [Group W] [TopologicalSpace W]
    (B : GroupFactors C W), IsConnectedReductive G → IsConnectedReductive S →
    IsConnectedReductive H → C.CarriesRoots →
    ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → P.IsKernel → OrdinaryComparison K D P Q → ∀ Δ, B.Absolute Δ →
    ∀ (y : Space H) (h : rationalPoints H), IsLieExponential H y h → QuasiSplitRow C h →
    ∀ {I : Type i} (T : TwistedTransferDatum.{0,i,j} (rationalPoints G) (MonoidHom.id _) I)
      (c : I), GroupRow C Δ T h c → ∀ t : rationalPoints H,
      t⁻¹ • y ∈ D.rows ∧ GroupRow C Δ T (t⁻¹ * h * t) c ∧
      ∀ {L : GroupScheme (Spec (CommRingCat.of F))}
        [IsAffineHom L.X.hom] [LocallyOfFiniteType L.X.hom] (p : H ⟶ L)
        (U : TwistedTransferDatum.{0,i,k} (rationalPoints L) (MonoidHom.id _) I),
        StableGroupRow U (rationalPoints.map p h) c →
        StableGroupRow U (rationalPoints.map p (t⁻¹ * h * t)) c

end Langlands.Endoscopy.Tempered
