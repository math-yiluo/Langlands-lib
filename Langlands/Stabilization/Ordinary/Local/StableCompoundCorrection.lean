import Langlands.Stabilization.Ordinary.Local.StableGermCorrection

/-! # Stable corrections in products over finite places -/

noncomputable section
open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Weighted.OrbitalGerm
open Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

/-- A product has correction equal to the raw product minus the product of
corrected rows. Take the span to allow cancellation across splitting terms. -/
def stableCompoundCorrections {W : Type} [Fintype W] [DecidableEq W] {F : W → Type}
    [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)] [∀ w, TopologicalSpace (F w)]
    [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    {X M : ∀ w, SourceSpace (F w)} (L : ∀ w, SourceLevi (X w) (M w))
    (D : ∀ w, GermCentre (M w)) (S : ∀ w, StableSource (M w)) :=
  let r := fun w => stableRow (M w).tests (sourceRows (M w) (S w))
  Submodule.span ℂ (Set.range fun p : ∀ w, ↥(stableGermCorrections (L w) (D w) (S w)) =>
    ((MultilinearMap.mkPiAlgebra ℂ W ℂ).compLinearMap (fun w => (p w).val.1),
      fun i : ∀ w, Regular (M w).α => (∏ w, (p w).val.1 (r w (i w))) -
        ∏ w, ((p w).val.1 (r w (i w)) - (p w).val.2 (i w))))

/-- The simultaneous correction recovers the projection to the stable fibres.
The raw regular comparison only needs cancellation of the total correction. -/
def StableCompoundCorrectionStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : W → Type) [∀ w, Field (F w)] [∀ w, ValuativeRel (F w)]
    [∀ w, TopologicalSpace (F w)] [∀ w, IsNonarchimedeanLocalField (F w)] [∀ w, CharZero (F w)]
    (X M : ∀ w, SourceSpace (F w)) (L : ∀ w, SourceLevi (X w) (M w))
    (D : ∀ w, GermCentre (M w)) (S : ∀ w, StableSource (M w)),
    let B := fun w => stableSourceOver (M w) (S w) ((D w).param.fibre (D w).c)
    let N := Filter.pi fun w => regularNear (M w).tests (D w).index {(D w).c} ⊓ 𝓟 (L w).L.regular
    let r := fun (i : ∀ w, Regular (M w).α) w => stableRow (M w).tests (sourceRows (M w) (S w)) (i w)
    let u := fun i w => (D w).ordinary (r i w)
    (∀ H : MultilinearMap ℂ (fun w => Dist (M w).tests) ℂ,
      (∀ᶠ i in N, H (u i) = 0) ↔ ∀ δ, (∀ w, δ w ∈ B w) → H δ = 0) ∧
    ∀ p ∈ stableCompoundCorrections L D S,
      (∀ᶠ i in N, p.1 (r i) - p.2 i = p.1 (u i)) ∧
      ((∀ᶠ i in N, p.1 (r i) = p.2 i) ↔ ∀ δ, (∀ w, δ w ∈ B w) → p.1 δ = 0) ∧
      ((∀ᶠ i in N, p.1 (r i) = 0) → ((∀ᶠ i in N, p.2 i = 0) ↔
        ∀ δ, (∀ w, δ w ∈ B w) → p.1 δ = 0)) ∧
      ∀ q ∈ stableCompoundCorrections L D S,
        (∀ δ, (∀ w, δ w ∈ stableSourceGeom (M w) (S w)) → p.1 δ = q.1 δ) → p.2 =ᶠ[N] q.2

end Langlands.Stabilization.Ordinary.Local
