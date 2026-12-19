import Langlands.Shimura.Unitary.KottwitzDualGroup
import Mathlib.RingTheory.Trace.Basic

noncomputable section

namespace Langlands.Endoscopy.UnitaryRegular
open Shimura.KottwitzDual
open scoped _root_.Matrix
universe u v

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- The Lie algebra equation for the signed antidiagonal in Appendix A.3. -/
def InLie (c : E ≃ₐ[F] E) (X : Matrix (Fin n) (Fin n) E) : Prop :=
  (X.map c)ᵀ * signedAntidiagonal n E + signedAntidiagonal n E * X = 0

/-- The positive simple part for the unitary group of size `n+1`. -/
def upper (t : Fin n → E) : Matrix (Fin (n+1)) (Fin (n+1)) E :=
  ∑ i : Fin n, Matrix.single i.castSucc i.succ (t i)

/-- The sum of the negative simple vectors. -/
def opposite (n : ℕ) (E : Type v) [Field E] : Matrix (Fin (n+1)) (Fin (n+1)) E :=
  (upper (fun _ : Fin n => (1 : E)))ᵀ

/-- On rational Lie algebra elements the negative simple sum represents
    the sum of the first superdiagonal entries for the half-trace pairing. -/
def UnitaryRegularStatement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [Field E] [CharZero F] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (c : E ≃ₐ[F] E), c ≠ 1 → ∀ n : ℕ,
    (∀ t : Fin n → E, InLie c (upper t) ↔ ∀ i, c (t i) = t i.rev) ∧
    InLie c (opposite n E) ∧
    (opposite n E) ^ (n+1) = 0 ∧ (opposite n E) ^ n ≠ 0 ∧
    ∀ X : Matrix (Fin (n+1)) (Fin (n+1)) E, InLie c X →
      algebraMap F E (Algebra.trace F E (Matrix.trace (X * opposite n E)) / 2) =
        ∑ i : Fin n, X i.castSucc i.succ

end Langlands.Endoscopy.UnitaryRegular
