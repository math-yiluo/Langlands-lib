import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.EvenPowerFrameStatement
import Langlands.GroupScheme.FormIsometry
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-! # Regular stable Lie classes in the bilinear classical groups -/

namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The differential identifies the rational Lie algebra with the matrix
model. Each regular stable class is the entire invariant fiber. -/
def ClassicalStableStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K],
    let classify := fun (Idx B : Type) [Fintype Idx] [DecidableEq Idx]
        (Z : Submodule F (Matrix Idx Idx F)) (χ : Z → B)
        (G : GroupScheme (Spec (CommRingCat.of F))) (ρ : MatrixRepresentation G Idx) =>
      ∃ (_ha : IsAffineHom G.X.hom) (_ht : LocallyOfFiniteType G.X.hom),
        ∃ L : Space G ≃ₗ[F] Z, (∀ y, (L y).val = ρ.tangentMatrix F y.toMul) ∧
        ∀ x, Regular G x → ∀ y, χ (L y) = χ (L x) ↔ y ∈ stable G K x
    let model := fun (Idx B : Type) [Fintype Idx] [DecidableEq Idx]
        (J : Matrix Idx Idx F) (sl : Prop) [Decidable sl]
        (Z : Submodule F (Matrix Idx Idx F)) (χ : Z → B) =>
      classify Idx B Z χ (FormIsometry.groupScheme (R := CommRingCat.of F) J sl)
        (FormIsometry.inclusion (R := CommRingCat.of F) J sl)
    (∀ (b : SplitBC.Family) (n : ℕ),
      model (SplitBC.Index b n) (Fin n → F) (SplitBC.gram b n F) (b = .oddSO)
        (SplitBC.lieSpace b n F) (fun x j => (x.val ^ (2 * j.val + 2)).trace)) ∧
    ∀ (m : ℕ) (d : Fˣ),
      model (EvenOrthogonal.Index m) (Option (Fin m) → F) (EvenOrthogonal.gram m d) True
        (EvenOrthogonal.lieSpace m d) EvenOrthogonal.evenInvariant

end Langlands.Endoscopy.Tempered
