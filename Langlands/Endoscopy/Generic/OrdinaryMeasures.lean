import Langlands.Endoscopy.Generic.OrdinaryAssembly

/-! # Common parameter measures for ordinary Lie transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- Construction of all ordinary integral data from geometric compatibility,
two pointwise kernel comparisons and the indicated analytic bounds. -/
def OrdinaryMeasuresStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
    C.CarriesRoots → OrdinaryGeometry C D → C.Compatible P R Q →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    (∀ x, Regular H x → ∀ T : Set (Space H), IsCompact T → ∃ M : ℝ, ∀ v ∈ T, ‖Q.iHat x v‖ ≤ M) →
    ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : MeasurableSpace Ω) (_ : OpensMeasurableSpace Ω)
      (m : Measure Ω) (p : Ω → OrdinaryRow K D) (W : Type) (_ : TopologicalSpace W) (c : Space H → W),
      Topology.IsQuotientMap c ∧ (∀ x y, c x = c y ↔ y ∈ LieKernel.stable H K x) ∧
      Topology.IsOpenEmbedding (fun w => c (p w).y) ∧ OrdinaryIntegrals D P Q m p c

end Langlands.Endoscopy.Generic
