import Langlands.Endoscopy.Transfer.CentralizerNorm

/-! # Central translation of the measures in a nonarchimedean matching row -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular source)
open scoped SimultaneousTransfer.PointInstances
universe u

/-- On matching pairs linked translations automatically transport source
measures. The translated row can be computed on any original transversal
by moving just the factor arguments and pulling back the test function. -/
def LinkedMeasuresStatement : Prop :=
  CentralNorm.CentralNormStatement.{u,u} → CentralizerNorm.CentralizerNormStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y) (z : centralPoints X.G) (w : centralPoints Y.J),
    CentralNorm.Linked A.N Y.E z w →
    (∀ (δ : Regular Y.φ) (p : Regular X.α), p.val ∈ A.N.locus Y.E δ →
      let q := regular X.α z p
      (∃ e : neutralPoints (X.D.model p).i ≃ₜ* neutralPoints (X.D.model q).i,
        (∀ a, (e a).val = a.val) ∧ MeasurePreserving e (X.D.neutral p).dh (X.D.neutral q).dh) ∧
      ∀ f : X.tests.Test, X.tests.orbital q f = X.tests.orbital p (source X z f)) ∧
    ∀ (δ ε : A.N.rows Y.E), ε.val = regular Y.φ w δ.val →
      ∀ (R : A.N.Representatives Y.E δ.val) (f : X.tests.Test),
        (A.A.matching X.d Y.s A.reps).row ε f =
          ∑ p ∈ R.reps, (A.N.twistRoot * A.N.extend Y.E A.A.Δ ε.val (z.val * p.val) *
            (X.D.index p : ℂ)⁻¹) * X.tests.orbital p (source X z f)

end Langlands.Endoscopy.Transfer
