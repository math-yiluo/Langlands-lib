import Langlands.Stabilization.Ordinary.Local.StableGermCorrection
import Langlands.Stabilization.Ordinary.Local.GermCentreRecovery
import Langlands.Stabilization.Ordinary.Local.MixedGermPassage

/-! # Mixed comparison with stable source inputs at the finite places -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted Langlands.Stabilization.Local.WeightedReal
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A stable source slice whose total correction vanishes on the ambient regular germ. -/
def MixedStableGermSlice {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) (D : GermCentre M) (S : StableSource M)
    (b : ↥(stableSourceGeom M S) → ℂ) : Prop :=
  ∃ p ∈ stableGermCorrections L D S, (∀ δ : stableSourceGeom M S, b δ = p.1 δ.val) ∧
    ∀ᶠ i in regularNear M.tests D.index {D.c} ⊓ 𝓟 L.L.regular, p.2 i = 0

/-- Equality on mixed inputs can be tested on the original stable rows at
finite places and measured common regular evaluations at real places. -/
def MixedStableGermStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : W → Type) [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)]
    [∀ w, TopologicalSpace (F w)] [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    (X M : ∀ w, SourceSpace (F w)) (L : ∀ w, SourceLevi (X w) (M w))
    (S : ∀ w, StableSource (M w)) (Z : ∀ w, Set (GermCentre (M w))),
    (∀ w, Nonempty (LocalTriplet (X w))) → (∀ w, GermCentreCover (Z w)) →
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
      (T : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (T v).Cover i)
      (R : ∀ v, (T v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
      (∀ v, ∀ i : (T v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
      (∀ v, kEquiCharts (R v) (C v)) →
      let D := fun w => ↥(stableSourceGeom (M w) (S w))
      let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
      let N := fun w (a : Z w) => regularNear (M w).tests a.val.index {a.val.c}
      let r := fun w => stableRow (M w).tests (sourceRows (M w) (S w))
      ∀ H G : MultilinearMap ℂ D (MultilinearMap ℂ E ℂ),
        (∀ (a : ∀ w, ↥(Z w)) (δ : ∀ w, D w), (∀ w, (δ w).val ∈ (a w).val.distributions) →
          ∀ x v, kEquiLocal (R v) (C v) ((H δ).toLinearMap x v) ∧
            kEquiLocal (R v) (C v) ((G δ).toLinearMap x v)) →
        (∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) → ∀ a : ∀ w, ↥(Z w),
          ∀ (δ : ∀ w, D w) (w : W),
            (∀ u, u ≠ w → (δ u).val ∈ (a u).val.distributions ∨
              ∃ i ∈ (L u).L.regular, (δ u).val = r u i) →
            MixedStableGermSlice (L w) (a w).val (S w) (fun τ =>
              H (Function.update δ w τ) y - G (Function.update δ w τ) y)) →
        (H = G ↔ ∀ y, (∀ v, kMeasuredRegular (R v) (C v) (y v)) →
          ∀ a : ∀ w, ↥(Z w), ∀ᶠ i in Filter.pi (fun w => N w (a w)),
            (∀ w, i w ∈ (L w).L.regular) → ∀ δ : ∀ w, D w,
              (∀ w, (δ w).val = r w (i w)) → H δ y = G δ y)

end Langlands.Stabilization.Ordinary.Local
