import Langlands.Stabilization.Local.Weighted.UnipotentComparison

/-! # The class and integral identities on unipotent support -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

open Expansions

def UnipotentComparisonLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M) (U : ComparisonDomain) (C : ComparisonInputs t L)
    (laws : DescentLaws.{0}), LocalInductionHypotheses (ComparisonAssertion U) t L →
    C.expands → EndoscopicWeightedIdentityRegular C →
    (∀ (i : C.E.Idx) (D : StableFibres (C.E.levi i).Y) (V : UnipotentDevelopment U C laws i D),
      V.δ.val ∈ D.over (D.Q.value 1) ∧ (V.P.transfer.fibre V.δ).val ∈ sourceOver M {1} ∧
      (∀ J ∈ classes V.H.S V.H.n, V.formula.rho J = V.weights.rho J (V.P.transfer.fibre V.δ)) ∧
      (C.E.ambient i).individual (C.stable i) V.δ.val =
        C.invariant.integral ((C.E.levi i).transfer.dualMap V.δ.val)) ∧
    ∀ D : C.E.Fibres, sourceOver M {1} ≤ C.E.unipotentSpan D →
      (∀ i, ∀ δ ∈ (D i).over ((D i).Q.value 1), (C.E.levi i).transfer.dualMap δ ≠ 0 →
        ∃ V : UnipotentDevelopment U C laws i (D i), V.δ.val = δ) →
      MeasuredAgreement M X (sourceOver M {1}) (C.E.integral C.stable) C.invariant.integral

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.UnipotentComparisonLaws
