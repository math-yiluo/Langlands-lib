import Langlands.Stabilization.Local.Weighted.LocalRows

/-! # Invariant evaluation on geometric distributions -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

/-- The ordinary character in the inner case and the representative
criterion for the invariant row in MW II.1.6. -/
def LocalRowsLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    (∀ t : LocalTriplet X, t.Inner → X.D.ω = 1) ∧
    ∀ (M : SourceSpace F) (L : SourceLevi X M) (I : InvariantInputs L),
      (∀ T : sourceGeom M, I.integral T.val = I.row T) ∧
      ∀ U : Dist M.tests →ₗ[ℂ] Dist X.tests,
        MeasuredAgreement M X (sourceGeom M) U I.integral ↔
          ∀ (T : sourceGeom M) (f : X.tests.Test),
            U T.val (X.tests.classOf f) = I.J T f - ∑ l, I.lower l T (I.φ l f)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.LocalRowsLaws
