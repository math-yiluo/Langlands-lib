import Langlands.Representation.Archimedean.RealGenericParameterReduction

/-!
# Uniqueness of the Langlands parameter of an irreducible `(𝔤𝔩_n(ℝ), O(n))`-module

The uniqueness half of the Langlands classification of `GL_n(ℝ)` (Knapp 1994, Theorem 1 (a),
(c); Mœglin 1997, Theorem 10a; Badulescu–Renard 2010, Theorem 3.3 (i), (iii)), for
`(𝔤, K)`-modules and the Library's real standard modules: two lists of real blocks in
Langlands order, with positive weights on the induced blocks, whose standard modules both map
nonzero into one irreducible admissible module, are permutations of each other. See the paired
Markdown.
-/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

universe uV

/-- Uniqueness of the Langlands quotient data of `GL_n(ℝ)`: if `(ρ, π)` is an irreducible
admissible `(𝔤𝔩_n(ℝ), O(n))`-module and `ds`, `es` are lists of real blocks of total rank `n`
in Langlands order, every induced block of either list having positive weight, and if the
`O(n)`-finite functions of the standard modules of `ds` and of `es` both have nonzero
intertwiners into `(ρ, π)`, then `ds` is a permutation of `es`. -/
def RealLanglandsQuotientUniqueStatement : Prop :=
  ∀ (n : ℕ) (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ds es : List RealBlock)
    (A : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] V)
    (B : kFiniteFunctions (realStandardModule n es) (unitaryCompact ℝ n) →ₗ[ℂ] V),
    IsRealGKModule n ρ π → IsIrreducibleGKModule ρ π → IsAdmissibleGKModule ρ →
      realRank ds = n → realRank es = n →
        IsRealLanglandsOrdered ds → IsRealLanglandsOrdered es →
          (∀ d : ComplexCharacterData, RealBlock.induced d ∈ ds → 0 < d.weight) →
            (∀ d : ComplexCharacterData, RealBlock.induced d ∈ es → 0 < d.weight) →
              A ≠ 0 → IsRealStandardIntertwiner n ρ π ds A →
                B ≠ 0 → IsRealStandardIntertwiner n ρ π es B →
                  ds.Perm es

end Langlands.Archimedean
