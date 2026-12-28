import Langlands.GroupScheme.Reductive.SplitKillingForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # The canonical form on sums of opposite root spaces -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.Lie GroupScheme.SplitKillingForm
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- The bracket characterization on a rational space mapped into the geometric
Lie algebra. Summing over both signs counts each root pair twice. -/
def IsBracketRootForm {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ G)
    {J : Type u} (D : RootDatum J (characterLattice T) (cocharacterLattice T))
    (R : Finset (characterLattice T)) {W : Type u} [AddCommGroup W] [Module F W]
    (emb : W → Additive (lieKernel G K)) (Q : QuadraticForm F W) : Prop :=
  ∀ w, let presents := fun (Y : characterLattice T → Additive (lieKernel G K))
        (z : characterLattice T → K) =>
      (∀ α ∈ R, Y α ∈ weightSpace i α) ∧ emb w = ∑ α ∈ R, Y α ∧
      ∀ j, D.root j ∈ R → ⁅Y (D.root j), Y (-D.root j)⁆ =
        z (D.root j) • corootVector i (D.coroot j)
    (∃ Y z, presents Y z) ∧
      ∀ Y z, presents Y z → 2 * algebraMap F K (Q w) = ∑ α ∈ R, z α

end Langlands.Endoscopy.Tempered
