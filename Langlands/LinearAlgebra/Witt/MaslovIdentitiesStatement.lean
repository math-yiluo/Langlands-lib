import Langlands.LinearAlgebra.Witt.Maslov

/-!
# The Maslov cocycle and its normalization

Fintzen–Kaletha, Appendix A.2, Proposition A.2.5. Cyclic symmetry and
invariance under isometries are supplied by `maslov_cyclic` and `maslov_map`.
-/

namespace Langlands.Witt

universe u

/-- The transposition sign, vanishing with a repeated argument and the
four-term identity for Lagrangians of a symplectic space. -/
def MaslovIdentities : Prop :=
  ∀ (k : Type u) [Field k] [Invertible (2 : k)]
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : LinearMap.BilinForm k V), η.IsAlt → η.Nondegenerate →
    ∀ (L M N : Submodule k V),
      IsLagrangian η L → IsLagrangian η M → IsLagrangian η N →
      maslov η L N M = -maslov η L M N ∧
      (L = M ∨ M = N ∨ N = L → maslov η L M N = 0) ∧
      ∀ (P : Submodule k V), IsLagrangian η P →
        maslov η M N P - maslov η L N P + maslov η L M P - maslov η L M N = 0

end Langlands.Witt
