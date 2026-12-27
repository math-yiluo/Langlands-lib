import Langlands.Endoscopy.Generic.OrdinaryCharts
import Langlands.Endoscopy.Generic.OrdinaryKernel
import Langlands.Endoscopy.LieKernel.OrbitalBound
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Ordinary Lie transfer from an atlas with open target charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe o

/-- Sufficient geometric, analytic and kernel comparison inputs for all ordinary
integral conditions. The invariant is the projection to stable classes. -/
def OrdinaryAssemblyStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (Q : Kernel H ψ) (L : Cartans G) (E : Cartans H)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (m : Measure Ω) (p : Ω → OrdinaryRow K D) (A : Charts P L m) (B : Charts Q E m),
    C.CarriesRoots → OrdinaryGeometry C D → P.IsKernel → Q.IsKernel →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    (∀ x, Regular H x → ∀ T : Set (Space H), IsCompact T → ∃ M : ℝ, ∀ v ∈ T, ‖Q.iHat x v‖ ≤ M) →
    Continuous (fun w => (p w).y) → OrdinaryAtlas p A B →
    (∀ i j, IsOpen (B.chart i j).region ∧ ContinuousOn (B.chart i j).param (B.chart i j).region) →
    ∃ (T : Type) (_ : TopologicalSpace T) (c : Space H → T),
      Topology.IsQuotientMap c ∧ (∀ x y, c x = c y ↔ y ∈ LieKernel.stable H K x) ∧
      Topology.IsOpenEmbedding (fun w => c (p w).y) ∧ OrdinaryIntegrals D P Q m p c


end Langlands.Endoscopy.Generic
