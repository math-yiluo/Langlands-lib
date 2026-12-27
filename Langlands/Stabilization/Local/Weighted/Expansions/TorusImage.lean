import Langlands.GroupScheme.AffinePointTopology
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.LocalField.PadicBridge
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Prescribed images on the rational points of a p-adic torus -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj PadicField.CanonicalLocalField

universe u

/-- The non-archimedean torus lemma of III.2.2, with the torus kernel
and geometric splitting of its construction. -/
def TorusImageStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : GroupScheme (Spec (CommRingCat.of F.Carrier))), IsTorus T →
    let R := CommAlgCat.of (CommRingCat.of F.Carrier) F.Carrier
    letI : TopologicalSpace R := F.canonicalTopologicalData.topology
    letI := T.affinePointsTopologicalSpace R
    let b := Spec.map (CommRingCat.ofHom (algebraMap F.Carrier (AlgebraicClosure F.Carrier)))
    let B := GroupScheme.baseChange b
    ∀ (U : OpenSubgroup (T.affinePoints R)) [Finite (T.affinePoints R ⧸ U.toSubgroup)],
      ∃ (P : GroupScheme (Spec (CommRingCat.of F.Carrier))) (f : P ⟶ T),
        IsTorus P ∧ IsTorus (GroupScheme.kernel f) ∧
        ConnectedSpace (B.obj (GroupScheme.kernel f)).X.left ∧
        (∃ r : B.obj T ⟶ B.obj P, r ≫ B.map f = 𝟙 _) ∧
        (P.affinePointsTarget f R).range = U.toSubgroup

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TorusImageStatement
