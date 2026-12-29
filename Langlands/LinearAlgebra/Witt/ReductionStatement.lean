import Langlands.LinearAlgebra.Witt.Quadratic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Witt reduction

Fintzen–Kaletha, Appendix A.1, Lemma A.1.1 and the additive inverse formula
immediately before it. The ambient quadratic form may be singular.
-/

namespace Langlands.Witt

universe u

/-- Reduction by an isotropic subspace, with descent specified on the nose,
and the additive inverse formula for arbitrary finite-dimensional forms. -/
def WittReduction : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (q : QuadraticForm k V),
    (∀ (W : Submodule k V), W ≤ W.orthogonalBilin q.polarBilin →
      let U := W.orthogonalBilin q.polarBilin
      let S := W.comap U.subtype
      ∃ r : QuadraticForm k (U ⧸ S),
        r.comp S.mkQ = q.comp U.subtype ∧ classOf q = classOf r) ∧
    classOf (-q) = -classOf q

end Langlands.Witt
