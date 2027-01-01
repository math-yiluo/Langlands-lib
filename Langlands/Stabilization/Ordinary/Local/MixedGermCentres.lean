import Langlands.Stabilization.Ordinary.Local.CompoundShalika
import Langlands.Stabilization.Ordinary.Local.GermCentreRecovery
import Langlands.Stabilization.Ordinary.Local.GermCentreRows

/-! # Mixed comparison on p-adic source spaces and measured real Levi spaces -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedReal
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- Two compound forms with locally represented real slices agree exactly
when they agree over common regular real tuples on the ambient regular
parts of all products of ordinary Shalika germs. -/
def MixedGermCentresStatement : Prop :=
  ∀ (W : Type) [Fintype W] (F : W → Type) [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)]
    [∀ w, TopologicalSpace (F w)] [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    (X M : ∀ w, SourceSpace (F w)) (L : ∀ w, SourceLevi (X w) (M w))
    (Z : ∀ w, Set (GermCentre (M w))),
    (∀ w, Nonempty (LocalTriplet (X w))) → (∀ w, GermCentreCover (Z w)) →
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
      (T : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (T v).Cover i)
      (R : ∀ v, (T v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
      (∀ v, ∀ i : (T v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
      (∀ v, kEquiCharts (R v) (C v)) →
      let D := fun w => ↥(sourceGeom (M w))
      let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
      let N := fun w (a : Z w) => regularNear (M w).tests a.val.index {a.val.c}
      ∀ H G : MultilinearMap ℂ D (MultilinearMap ℂ E ℂ),
        (∀ (a : ∀ w, ↥(Z w)) (δ : ∀ w, D w), (∀ w, (δ w).val ∈ (a w).val.distributions) →
          ∀ x v, kEquiLocal (R v) (C v) ((H δ).toLinearMap x v) ∧
            kEquiLocal (R v) (C v) ((G δ).toLinearMap x v)) →
        (H = G ↔ ∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) →
          ∀ a : ∀ w, ↥(Z w), ∀ᶠ i in Filter.pi (fun w => N w (a w)),
            (∀ w, i w ∈ (L w).L.regular) → ∀ δ : ∀ w, D w,
              (∀ w, (δ w).val = (a w).val.ordinary ((M w).tests.eval (i w))) → H δ y = G δ y)

end Langlands.Stabilization.Ordinary.Local
