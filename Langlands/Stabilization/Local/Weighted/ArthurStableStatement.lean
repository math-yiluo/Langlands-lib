import Langlands.Stabilization.Local.Weighted.ArthurStable

/-! # Comparison with the untwisted stable recursion -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

def ArthurStableLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (t : LocalTriplet X) (L : SourceLevi X M), X.α = Iso.refl _ → M.α = Iso.refl _ →
    ∀ (S : StableInputs t L) (B : LocalSystemB X) (H : Submodule ℂ (Dist M.tests)),
      let U := S.invariant B.unit
      let V := S.integral B.unit
      let D := H ⊓ stableSourceGeom M S.levi
      X.D.ω = 1 ∧ (∀ s α, B.unit.value s α = 1) ∧
      (∀ i, matrixCenterIndex (S.E.entry i).datum =
        Coefficient.barredCentreOrder (S.E.entry i).datum) ∧
      (ArthurStableData.common S B).Equations H U.integral V ∧
      (∀ I E, (ArthurStableData.common S B).Equations H I E →
        MeasuredAgreement M X D V E) ∧
      ∀ A : ArthurStableData S,
        (∃! σ : S.E.K ≃ A.K, ∀ i, A.sameParameter i (σ i)) ∧
        (A.Matched B H → A.ProperLevis B H → ∀ I E, A.Equations H I E →
        (∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ f : X.tests.Test,
          V δ.val (X.tests.classOf f) - E δ.val (X.tests.classOf f) =
          U.J ⟨δ.val, δ.property.1⟩ f - A.invariant.J ⟨δ.val, δ.property.1⟩ f) ∧
        (MeasuredAgreement M X D V E ↔
          ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ f : X.tests.Test,
            U.J ⟨δ.val, δ.property.1⟩ f = A.invariant.J ⟨δ.val, δ.property.1⟩ f))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ArthurStableLaws
