import Langlands.Ngo.Local.SpringerLattice
import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound

/-! # Interpolating Picard translations modulo the component lattice -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.IndSchemePresentation

namespace Langlands.Ngo.Local

/-- Picard sequences with torsion component classes lift to the product ring.
An arbitrary sequence can be so lifted after translation by a component lattice. -/
def PicardSequenceStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let F := c.picard a
    let A := CommAlgCat.of K K
    let R := CommAlgCat.of K (ℕ → K)
    ∀ P : IndSchemePresentation (F ⋙ forget CommGrpCat),
      letI : TopologicalSpace (F.obj A) := P.geometricTopology
      (∀ x : ℕ → F.obj A, (∀ i, ∃ n : ℕ, 0 < n ∧ (x i) ^ n ∈ connectedComponent (1 : F.obj A)) →
        ∃ z : F.obj R, ∀ i, F.map (sequenceEval K i) z = x i) ∧
      ∀ (Λ : Type u) [CommGroup Λ] (l : Λ →* F.obj A), c.IsComponentLift a l P →
        ∀ x : ℕ → F.obj A, ∃ (j : ℕ → Λ) (z : F.obj R),
          ∀ i, x i = l (j i) * F.map (sequenceEval K i) z

end Langlands.Ngo.Local
