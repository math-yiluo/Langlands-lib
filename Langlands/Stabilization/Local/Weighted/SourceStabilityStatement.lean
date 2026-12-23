import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # Regular support and measured stability criteria -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u

/-- Coordinate criteria for the domains and conclusions of MW II.1.10,
II.1.16 and III.7.4(1). -/
def SourceStabilityLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M X : SourceSpace F),
    (∀ L : SourceLevi X M, regularGeom L ≤ sourceGeom M ∧
      ∀ p : L.L.regular, M.tests.eval p.val ∈ regularGeom L) ∧
    (∀ (R : StableSource X) (p : Regular X.α),
      stableRow X.tests (sourceRows X R) p ∈ stableSourceGeom X R ∧
      ∀ f, stableRow X.tests (sourceRows X R) p (X.tests.classOf f) =
        ∑ r ∈ (R.classes p).reps, X.D.normalized X.d r f) ∧
    ∀ (D : Submodule ℂ (Dist M.tests)) (I : Dist M.tests →ₗ[ℂ] Dist X.tests),
      (∀ J, MeasuredAgreement M X D I J ↔ ∀ γ ∈ D, I γ = J γ) ∧
      ∀ R : StableSource X, MeasuredStability M X R D I ↔
        ∀ δ ∈ D, I δ ∈ stableDual X.tests (sourceRows X R)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SourceStabilityLaws
