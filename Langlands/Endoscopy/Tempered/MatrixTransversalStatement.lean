import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.GroupScheme.Lie.SemisimpleElement

/-! # Rational orbit representatives in matrix coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- A regular transversal in a stable Lie class supplies the orbit and
separability conditions for slicing a fiber of a matrix invariant. -/
def MatrixTransversalStatement : Prop :=
  ∀ {F K E Idx H B : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    [Field E] [Algebra F E] [Fintype Idx] [DecidableEq Idx] [Group H]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {m n : ℕ} {x : Space G} {X : Fin m → Space G}
    {Z : Submodule F (Matrix Idx Idx E)} [MulAction H Z]
    (L : Space G → Z) (b : rationalPoints G → H) (χ : Z → B)
    (ρ : MatrixRepresentation G (Fin n)) (T : Matrix (Fin n) Idx E),
    LieOrbitRepresentatives (rationalPoints G) (stable G K x) X →
    (∀ j, Regular G (X j)) →
    Function.Surjective L → (∀ g : rationalPoints G, ∀ z, L (g • z) = b g • L z) →
    (∀ z, χ (L z) = χ (L x) ↔ z ∈ stable G K x) →
    Function.Injective (fun A : Matrix Idx Idx E => T * A) →
    (∀ z, T * (L z).val = (ρ.tangentMatrix F z.toMul).map (algebraMap F E) * T) →
    (∀ j l, ∀ g : rationalPoints G, g • X j = X l → j = l) ∧
    (∀ j, ∃ p : Polynomial F, p.Separable ∧ Polynomial.aeval (L (X j)).val p = 0) ∧
    0 < m ∧ (∀ j, χ (L (X j)) = χ (L x)) ∧
    (∀ y, χ y = χ (L x) → ∃ j, ∃ g : H, g⁻¹ • L (X j) = y)

end Langlands.Endoscopy.Tempered
