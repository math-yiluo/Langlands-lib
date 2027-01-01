import Langlands.Endoscopy.Tempered.ClassicalCharpolyStatement
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric matrix orbits in the classical invariant fibers -/

namespace Langlands.Endoscopy.Tempered
open _root_.Matrix TraceCartan _root_.Polynomial
open scoped _root_.Matrix

/-- The spectral conditions are imposed on the base point only.
In the unitary case the embedding selects one of the two split factors. -/
def ClassicalFibersStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [IsAlgClosed K],
    (∀ (f : F →+* K) (b : SplitBC.Family) (n : ℕ) (x y : SplitBC.lieSpace b n F),
      (x.val.map f).charpoly.Separable →
      ((fun j : Fin n => trace (x.val ^ (2*j.val + 2))) =
       (fun j : Fin n => trace (y.val ^ (2*j.val + 2))) ↔
       ∃ Q : Matrix (SplitBC.Index b n) (SplitBC.Index b n) K, IsUnit Q ∧
         Qᵀ * (SplitBC.gram b n F).map f * Q = (SplitBC.gram b n F).map f ∧
         (b = .oddSO → Q.det = 1) ∧ Q * x.val.map f = y.val.map f * Q)) ∧
    (∀ (f : F →+* K) (m : ℕ) (d : Fˣ) (x y : EvenOrthogonal.lieSpace m d),
      ((x.val.map f).charpoly.Separable ∨
        ∃ p : K[X], (x.val.map f).charpoly = X ^ 2 * p ∧ p.Separable ∧ p.eval 0 ≠ 0) →
      (EvenOrthogonal.evenInvariant x = EvenOrthogonal.evenInvariant y ↔
       ∃ Q : Matrix (EvenOrthogonal.Index m) (EvenOrthogonal.Index m) K, Q.det = 1 ∧
         Qᵀ * (EvenOrthogonal.gram m d).map f * Q = (EvenOrthogonal.gram m d).map f ∧
         Q * x.val.map f = y.val.map f * Q)) ∧
    ∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (f : Extension a →+* K)
      (n : ℕ) (x y : UnitaryRegular.lieSpace a n),
      (x.val.map f).charpoly.Separable →
      ((fun j : Fin n => (2 : F)⁻¹ * Algebra.trace F (Extension a)
        (trace (UnitaryRegular.unitaryPowerWeight a j.val • x.val ^ (j.val + 1)))) =
       (fun j : Fin n => (2 : F)⁻¹ * Algebra.trace F (Extension a)
        (trace (UnitaryRegular.unitaryPowerWeight a j.val • y.val ^ (j.val + 1)))) ↔
       ∃ Q : Matrix (Fin n) (Fin n) K, IsUnit Q ∧ Q * x.val.map f = y.val.map f * Q)

end Langlands.Endoscopy.Tempered
