import Langlands.Stabilization.Ordinary.Local.GermTransferRows

/-! # Comparing mixed forms on individual regular transfers -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedReal
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- At the finite places test the mixed comparison on products of individual
transfer rows lying over neighbourhoods of the specified parameters. -/
def MixedGermTransferStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : W → Type) [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)]
    [∀ w, TopologicalSpace (F w)] [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    (X M : ∀ w, SourceSpace (F w)) (L : ∀ w, SourceLevi (X w) (M w))
    (A : ∀ w, LeviTransfers (L w)) (Z : ∀ w, Set (GermCentre (M w))),
    DescentLaws.{0} → (∀ w, ∀ a : Z w, GermRegularOpen (L w) a.val) →
    (∀ w, Nonempty (LocalTriplet (X w))) → (∀ w, GermCentreCover (Z w)) →
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
      (T : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (T v).Cover i)
      (R : ∀ v, (T v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
      (∀ v, ∀ i : (T v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
      (∀ v, kEquiCharts (R v) (C v)) →
      let D := fun w => ↥(sourceGeom (M w))
      let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
      ∀ H G : MultilinearMap ℂ D (MultilinearMap ℂ E ℂ),
        (∀ (a : ∀ w, ↥(Z w)) (δ : ∀ w, D w), (∀ w, (δ w).val ∈ (a w).val.distributions) →
          ∀ x v, kEquiLocal (R v) (C v) ((H δ).toLinearMap x v) ∧
            kEquiLocal (R v) (C v) ((G δ).toLinearMap x v)) →
        (∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) → ∀ a : ∀ w, ↥(Z w),
          ∀ (δ : ∀ w, D w) (w : W),
            (∀ u, u ≠ w → (δ u).val ∈ (a u).val.distributions ∨
              (δ u).val ∈ germTransferRows (A u) (a u).val Set.univ) →
            MixedWeightedGermSlice (L w) (a w).val (fun τ =>
              H (Function.update δ w τ) y - G (Function.update δ w τ) y)) →
        (H = G ↔ ∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) →
          ∀ a : ∀ w, ↥(Z w), ∃ U : ∀ w, Set (a w).val.param.T,
            (∀ w, U w ∈ 𝓝 (a w).val.c) ∧ ∀ δ : ∀ w, D w,
              (∀ w, (δ w).val ∈ germTransferRows (A w) (a w).val (U w)) → H δ y = G δ y)

end Langlands.Stabilization.Ordinary.Local
