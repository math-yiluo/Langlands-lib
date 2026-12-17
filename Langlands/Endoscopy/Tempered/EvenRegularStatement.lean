import Langlands.Endoscopy.Classical.EvenOrthogonalStatement

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal
open scoped _root_.Matrix
universe u v

/-- The chain indexed from zero, with an extra copy of the final index for
    the other end of the fork. Both summands are empty for the binary group. -/
abbrev Simple (m : ℕ) := Fin m ⊕ {i : Fin m // i.val + 1 = m}

variable {m : ℕ}

def rootRow (i : Simple m) : Index m := .inl (some (Sum.elim id Subtype.val i))

def rootCol : Simple m → Index m
  | .inl i => .inl (if h : i.val + 1 < m then some ⟨i.val + 1, h⟩ else none)
  | .inr _ => .inr none

/-- Appendix A.3 in the split coordinates numbered by `position`. -/
def positiveSimple (K : Type*) [Field K] (i : Simple m) : Matrix (Index m) (Index m) K :=
  Matrix.single (rootRow i) (rootCol i) 1 -
    Matrix.single (rootCol i).swap (rootRow i).swap 1

def negativeSimple (K : Type*) [Field K] (i : Simple m) : Matrix (Index m) (Index m) K :=
  (positiveSimple K i)ᵀ

/-- The diagonal of the conjugator in rational and split coordinates. -/
def regularEntry (m : ℕ) (F : Type*) [Field F] : Index m → F
  | .inl (some i) => 2 ^ (m - i.val)
  | .inr (some i) => (2 ^ (m - i.val))⁻¹
  | _ => 1

/-- The D.5 trace normalization in the rational even special orthogonal group. -/
def EvenRegularStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    ∃ g : special m d, matrix g.val = Matrix.diagonal (regularEntry m F) ∧
      ∀ (K : Type v) [Field K] [Algebra F K] [IsGalois F K] (r : K),
        r ^ 2 = algebraMap F K d.val →
        let D := sourceMatrix r g.val
        D = Matrix.diagonal (regularEntry m K) ∧
        (∀ i j : Simple m, Matrix.trace (positiveSimple K i * negativeSimple K j) =
          if i = j then 2 else 0) ∧
        D * (∑ i : Simple m, negativeSimple K i) * D⁻¹ =
          ∑ i : Simple m, (2 : K)⁻¹ • negativeSimple K i

end Langlands.Endoscopy.EvenOrthogonal
