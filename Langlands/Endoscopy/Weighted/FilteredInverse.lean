import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A uniform polynomial formula for the inverse of a filtered displacement -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

/-- Fix the polynomial multiplication law and a bound on the filtration length.
One polynomial in the entries of `A`, the reciprocal determinant of `1 - A`
and the target coordinates inverts every admissible displacement. -/
def FilteredInverseStatement : Prop :=
  ∀ (F : Type t) [Field F] (n d : ℕ)
    (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F),
    ∃ q : Fin n → MvPolynomial (((Fin n × Fin n) ⊕ Unit) ⊕ Fin n) F,
    ∀ A : Matrix (Fin n) (Fin n) F,
      let L := 1 - A
      let Δ := fun v : Fin n → F => fun i => MvPolynomial.eval (Sum.elim (-(A.mulVec v)) v) (p i)
      let y := fun w : Fin n → F => fun i => MvPolynomial.eval
        (Sum.elim (Sum.elim (Function.uncurry A) (fun _ : Unit => L.det⁻¹)) w) (q i)
      L.det ≠ 0 → ∀ W : ℕ → Submodule F (Fin n → F),
        W 0 = ⊤ → W d = ⊥ → Antitone W →
        (∀ i, ∀ s ∈ W i, L.mulVec s ∈ W i) →
        (∀ i v, ∀ s ∈ W i, Δ (v + s) - Δ v - L.mulVec s ∈ W (i+1)) →
        Function.LeftInverse y Δ ∧ Function.RightInverse y Δ

end Langlands.Endoscopy.Weighted.Unramified
