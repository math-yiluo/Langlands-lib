import Langlands.Stabilization.Local.Weighted.Expansions.TorusPowers
import Langlands.Stabilization.Local.Weighted.Expansions.InnerUntwisting

/-! # Finite index of the central image in a torus quotient -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The rational image of the scheme centre contains all powers of some
positive degree. This gives the finite quotient of III.2.4, also for the
abstract centre of the group of rational points. -/
def CentralQuotientStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {H D : GroupScheme (Spec (CommRingCat.of F.Carrier))} (q : H ⟶ D),
    IsConnectedReductive H → IsTorus D → Surjective q.hom.hom.left →
    let S := CommRingCat.of F.Carrier
    let L := CommAlgCat.of S F.Carrier
    let R := (algSpec S).obj (.op L)
    letI : TopologicalSpace L := F.canonicalTopologicalData.topology
    letI := D.affinePointsTopologicalSpace L
    let Z : Subgroup (H.affinePoints L) := (GroupScheme.center H).carrier R
    let Q := H.affinePointsTarget q L
    (∃ n : ℕ, 0 < n ∧ ∀ x : D.affinePoints L, x ^ n ∈ Z.map Q) ∧
      Z ≤ Subgroup.center (H.affinePoints L) ∧
      ∀ C : Subgroup (H.affinePoints L), Z ≤ C →
        IsOpen (C.map Q : Set (D.affinePoints L)) ∧ Finite (D.affinePoints L ⧸ C.map Q)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralQuotientStatement
