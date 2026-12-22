import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Contraction by diagonal weights modulo an order -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

/-- Projection onto the axes of degree `a`. -/
def degreeProjector {ι : Type} [DecidableEq ι] (E : Type) [Field E]
    (d : ι → ℤ) (a : ℤ) : Matrix ι ι E :=
  Matrix.diagonal fun i => if d i = a then 1 else 0

/-- When the order contains the weight projectors, one diagonal action
contracts the raising operators and realizes all inverse shifts modulo
the order by strictly raising operators in the same linear space. -/
def WeightContractionStatement : Prop :=
  ∀ {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    {Y : Type} [AddCommGroup Y] [Module F Y] {G : Type} [Group G] [MulAction G Y]
    (C : Y →ₗ[F] Matrix ι ι E) (M : Subring (Matrix ι ι E)) (d : ι → ℤ)
    (p : Fˣ) (g : G),
    Function.Injective (fun k : ℤ => (p : F) ^ k) →
    (∀ z ∈ M, (p : F) • z ∈ M) → (∀ a, degreeProjector E d a ∈ M) →
    (∀ (z : Y) i j, C (g • z) i j = (p : F) ^ (d i - d j) • C z i j) →
    ∀ x : Y, C x ∈ M → (∀ i j, C x i j ≠ 0 → d j < d i) →
    C (p⁻¹ • g • x) ∈ M ∧
      ∀ r : Y, C r ∈ M → ∃ u : Y, C (u - g⁻¹ • r) ∈ M ∧
        ∀ i j, C u i j ≠ 0 → d j < d i

end Langlands.Endoscopy.Tempered
