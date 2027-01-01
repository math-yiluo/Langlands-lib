import Langlands.Endoscopy.Transfer.OrdinaryTransferReduction
import Langlands.Endoscopy.Transfer.TargetRow

/-! # Stable neighborhoods and target geometry for ordinary lower data -/

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe v z w

/-- An algebraic homomorphism followed by translation in the upper
extension, intertwining the lower twist with the twisted adjoint action. -/
def TargetSlice.Algebraic {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Y V : StableSpace F} {s : Slice Y.θ V.H}
    (B : TargetSlice Y V s) : Prop :=
  ∃ j : V.J ⟶ Y.J, (∀ x, B.lift x = rationalPoints.map j x * B.lift 1) ∧
    V.φ.hom ≫ j = j ≫ (adjointAt Y.φ (B.lift 1)).hom

/-- Whole stable classes of small ordinary rows lie in a clopen central
domain with prescribed control of the projected rational orbits. On a
semisimple slice with connected base stabilizer or separated classes
this gives target geometry from algebraic lifts, unshifted measures
and a weight comparison. -/
def TargetGeometryStatement : Prop :=
  Tempered.QuasiSplitRowsStatement → Tempered.SmallStableStatement.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching X Y),
    (Nonempty (Exponential.OrdinaryGroupData A) →
      ∀ O ∈ 𝓝 (1 : rationalPoints Y.H),
      ∃ W : Set (rationalPoints Y.J), IsClopen W ∧ 1 ∈ W ∧
        (∀ c x, x ∈ W → Y.E.includeCenter c * x ∈ W) ∧
        (∀ x ∈ W, ∃ m, Y.E.project (Y.S.action.act m x) ∈ O) ∧
        ∀ᶠ p in comap (fun p : Rows A => p.val.val) (𝓝 1),
          ∀ y, geometricConjugate Y.φ p.val.val y → y ∈ W) ∧
    ∀ {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
      {C : Parameters A S T} {t : T} (D : Chart.{0,v,z,w} C t)
      (i : D.I), Nonempty (Exponential.OrdinaryGroupData (D.lower i)) →
      (ConnectedSpace D.tgt.model.Z.X.left ∨
        ∀ᶠ p in D.filter, ∀ z, D.tgt.NoFusion (D.V.E.project (D.q p).val) z) →
      ∀ B : TargetSlice Y D.V D.tgt, B.Algebraic →
        (∀ᶠ p in D.filter, ∀ x ∈ (D.V.S.representatives (D.q p)).reps,
          ∀ r : Regular Y.φ, r.val = B.lift x.val →
            (Y.S.measures r).dh.map Subtype.val =
              (D.V.S.measures x).dh.map (fun m => B.j m.val)) →
        (∃ b : ℂˣ, ∀ᶠ p in D.filter, ∀ c,
          geometricConjugate Y.φ p.val.val.val (Y.E.includeCenter c * B.lift (D.q p).val) →
            (Y.S.χ c)⁻¹ = b * D.weight p) →
        D.TargetGeometry

end Langlands.Endoscopy.Transfer.Descent
