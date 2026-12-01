import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.MvPolynomial.Basic

/-! # A general linear combination of jet-generating functions -/

universe u v

open scoped TensorProduct

namespace Langlands.RingTheory

/-- General linear combinations of jet-generating functions have nonvanishing differential
along their zeros. Let `A` be a standard smooth algebra of relative dimension `n` over a
field `k`, and let `f₁, …, f_r ∈ A` be such that the jets `(f_j, df_j)` span `A × Ω[A⁄k]`
as an `A`-module. Then there is a nonzero polynomial `P` in `r` variables over `k` such that
for every `v ∈ k^r` with `P(v) ≠ 0`, the function `h = ∑ v_j f_j` has nonzero differential
`dh` in the cotangent fibre `κ(q) ⊗[A] Ω[A⁄k]` at every prime `q` of `A` containing `h`. -/
def JetGeneratingGeneralSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A] (n r : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension n k A →
      ∀ f : Fin r → A,
        Submodule.span A (Set.range fun j ↦ (f j, KaehlerDifferential.D k A (f j))) = ⊤ →
          ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
            ∀ v : Fin r → k, MvPolynomial.eval v P ≠ 0 →
              ∀ (q : Ideal A) [q.IsPrime], ∑ j, v j • f j ∈ q →
                (1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D k A (∑ j, v j • f j) ≠ 0

end Langlands.RingTheory
