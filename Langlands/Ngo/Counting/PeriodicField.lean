import Langlands.Ngo.Counting.CyclicCocycle
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent of periodic elements along an unramified field embedding -/

namespace Langlands.Ngo.Counting

open IntermediateField Function

universe u v w

/-- If the fixed elements of the larger field descend, the same is true of
all elements fixed by any positive power of Frobenius. -/
def PeriodicFieldStatement : Prop :=
  ∀ (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (I : Subgroup Gal(K/F)) [I.Normal] (Fr : Gal(K/F)), IsFrobeniusLift I Fr →
    let U := fixedField I
    ∀ (E : Type w) [Field E] [Algebra F E] (j : U →ₐ[F] E) (σ : Gal(E/F)),
      (∀ a, j (Fr.restrictNormal U a) = σ (j a)) →
      (∀ x, σ x = x → ∃ a, j a = x) →
      ∀ n : ℕ, 0 < n → ∀ x : E, IsPeriodicPt σ n x ↔
        ∃ a : U, j a = x ∧ (Fr ^ n) a.val = a.val

end Langlands.Ngo.Counting
