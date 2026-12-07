import Langlands.Representation.Archimedean.StandardQuotientFactorization
import Langlands.Representation.Archimedean.ComplexGenericParameterReduction

/-! # Langlands exponent dominance for the constituents of a complex standard module

For two Langlands-ordered lists `ds` and `es` of `n` complex characters, an irreducible
admissible `(𝔤𝔩_n(ℂ), U(n))`-module that is a subquotient of the `U(n)`-finite standard module
of `ds` and a Langlands quotient of the standard module of `es` has dominated real exponents:
the real parts of the exponents of `es` and of `ds` have the same sum, every initial sum for
`es` is at most the corresponding one for `ds`, and one of them is strictly smaller when the
subquotient comes from a proper stable subspace. This file states the comparison and does
not prove it.
-/

noncomputable section

open Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV

local notation:max "Vstd" n:max ds:max =>
  kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)

/-- Langlands exponent dominance for the constituents of a complex standard module
(Borel–Wallach 2000, IV.4.13; Casselman 1989, Proposition 4.9), in the ordering of Knapp
1994, (4.3) and Theorem 4. Let `ds` and `es` be lists of `n` complex characters
`z ↦ (z/‖z‖)^l ‖z‖^(2t)`, both with weakly decreasing real parts `Re t`. Let `(ρ, π)` be an
irreducible admissible `(𝔤𝔩_n(ℂ), U(n))`-module, let `W` be a subspace of the `U(n)`-finite
functions of the standard module of `ds` that is stable under right translation by `U(n)` and
under the right derivatives, and let `q : W → V` be a surjective map respecting both actions.
Suppose a nonzero intertwining map `p` from the `U(n)`-finite functions of the standard module
of `es` to `V` exists. With `a` and `b` the lists of real parts of the exponents of `es` and
`ds`, the totals agree, every initial sum of `a` is at most that of `b`, and if `W` is proper
some initial sum of `a` is strictly smaller than that of `b`. -/
def ComplexLanglandsConstituentDominanceStatement : Prop :=
  ∀ (n : ℕ) (ds es : List ComplexCharacterData), ds.length = n → es.length = n →
    IsComplexLanglandsOrdered ds → IsComplexLanglandsOrdered es →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
      (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V),
      IsComplexGKModule n ρ π → IsIrreducibleGKModule ρ π → IsAdmissibleGKModule ρ →
      ∀ (W : Submodule ℂ (Vstd n ds))
        (hW : IsGKSubmodule (complexStandardRep n ds) (complexStandardLie n ds) W)
        (q : W →ₗ[ℂ] V), IsGKSubquotientMap ρ π hW q →
        ∀ p : Vstd n es →ₗ[ℂ] V, p ≠ 0 → IsComplexStandardIntertwining n ρ π es p →
          let a := es.map fun d => d.exponent.re
          let b := ds.map fun d => d.exponent.re
          a.sum = b.sum ∧
            (∀ k : ℕ, (a.take k).sum ≤ (b.take k).sum) ∧
            (W ≠ ⊤ → ∃ k : ℕ, (a.take k).sum < (b.take k).sum)

end Langlands.Archimedean
