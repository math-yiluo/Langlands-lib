import Langlands.Endoscopy.Transfer.SliceTube

/-! # Stable lifting through a semisimple slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent

open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u v z w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y V : StableSpace F} {s : Slice Y.θ V.H}

namespace TargetSlice
variable (B : TargetSlice Y V s)

/-- Compatibility at a lifted representative and containment of the full
stabilizer of the lift in the acting group of the slice. -/
def Compatible (x : Regular V.φ) (r : Regular Y.φ) : Prop :=
  (∀ g, Y.S.action.act g r.val = r.val → g ∈ B.j.range) ∧
  neutralPoints (Y.S.projection r).i = (neutralPoints (V.S.projection x).i).map B.j ∧
  (Y.S.measures r).dh.map Subtype.val =
    (V.S.measures x).dh.map (fun m => B.j m.val)

/-- Geometric comparison on the slice and measure compatibility for one
stable sum. The central translate is fixed for the entire sum. -/
def Row (p : Regular Y.φ) (q : Regular V.φ) (c : rationalPoints Y.E.C.toGrp) : Prop :=
  (∀ w ∈ B.W, geometricConjugate Y.φ p.val (Y.E.includeCenter c * B.lift w) ↔
    geometricConjugate V.φ q.val w) ∧
  ∀ x ∈ (V.S.representatives q).reps, (∀ m, V.S.action.act m x.val ∈ B.W) ∧
    ∃ r : Regular Y.φ, r.val = Y.E.includeCenter c * B.lift x.val ∧ B.Compatible x r

end TargetSlice

variable {X : SourceSpace F} {S : Type w} {T : Type z} [TopologicalSpace S]
  [TopologicalSpace T] {A : LocalMatching X Y} {C : Parameters A S T} {t : T}

/-- The character of the change of lift realizes the chart weight up to
one nonzero scalar, independent of the row. -/
def Chart.TargetGeometry (D : Chart.{u,v,z,w} C t) : Prop :=
  ∃ B : TargetSlice Y D.V D.tgt, B.IsChart ∧ ∃ b : ℂˣ,
    ∀ᶠ p in D.filter, ∃ c : rationalPoints Y.E.C.toGrp,
      (Y.S.χ c)⁻¹ = b * D.weight p ∧ B.Row p.val.val (D.q p) c

/-- Stable orbital integrals lift even when several lower rational classes
contribute to one upper rational class. -/
def StableSliceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
    {A : LocalMatching X Y} {C : Parameters A S T} {t : T} (D : Chart.{u,v,z,w} C t),
    D.TargetGeometry → D.Lifts

end Langlands.Endoscopy.Transfer.Descent
