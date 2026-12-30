import Langlands.Endoscopy.Generic.StableKernel
import Langlands.Endoscopy.LieGlobal.OrdinaryReduction

/-! # The identity comparison from diagrams with trivial endoscopic element -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

/-- The ordinary datum on actual diagrams, normalized to one on its image. -/
def unitDiagramData {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (C : OrdinaryContext K H H H) : OrdinaryData H H := by
  classical
  exact {
    rows := C.Rows
    image := fun y x => Nonempty (C.Diagram y x)
    Δ := fun y x => if Nonempty (C.Diagram y x) then 1 else 0
    support := by intro y x; split <;> simp_all }

/-- The two comparisons use only forward fibres at regular rows and reverse
fibres at regular source points. -/
def IdentityIncidence {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (C : OrdinaryContext K H H H) : Prop :=
  (∀ y, Regular H y → y ∈ C.Rows) ∧
  ∀ y x, Regular H y ∨ Regular H x →
    (Nonempty (C.Diagram y x) ↔ x ∈ LieKernel.stable H K y)

/-- Evaluation of the identity relative factor and passage from ordinary
kernel comparison to the stable sums used in Fourier transfer. -/
def IdentityComparisonStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K H H H), C.datum.s = 1 → (∀ σ, C.u σ = 1) →
    (∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x') (v : ℂ),
      OrdinaryContext.RelativeValue d d' v → v = 1) ∧
    ((∀ {y x y' x'} (d : C.Diagram y x) (d' : C.Diagram y' x'),
        ∃ v, OrdinaryContext.RelativeValue d d' v) →
      OrdinaryGeometry C (unitDiagramData C) ∧
      ∀ {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ),
        IdentityIncidence C → C.Compatible Q Q Q → LieGlobal.OrdinaryKernels.{u} →
        OrdinaryComparison K (identityLieData K H) Q Q)

end Langlands.Endoscopy.Generic
