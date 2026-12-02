import Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction
import Langlands.Automorphic.ComplexPlaceParameterWeights
import Langlands.LocalFactor.ArchimedeanPairFactor
import Mathlib.Analysis.Meromorphic.Order

/-!
# Isolating one complex place by twists of large weight

Statement only (no proof). For a list `ds` of complex character data and one more character
`μ`, `complexTwistGammaQuotient ds μ` is the quotient `L(1 - z, ds^∨ × μ^∨) / L(z, ds × μ)` of
the archimedean pair L-factors, that is the archimedean gamma factor of the twist of `ds` by `μ`
without its epsilon factor. The statement: let `A u`, `B u` be lists of complex character data
indexed by a finite set of places `u`, and `v` one of the places. If for every bound `N` there
are unitary characters `μ u` of weight at least `N` at `v` and of at least twice that weight at
the other places, such that the sums over `u` of the orders of the twisted gamma quotients of
`A u` and of `B u` agree at every point, then `A v` and `B v` have the same multiset of `z`
exponents and the same multiset of `z̄` exponents. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uV

namespace Langlands.LocalFactor.Archimedean

/-- The archimedean gamma quotient `L(1 - z, ds^∨ × μ^∨) / L(z, ds × μ)` of a list of complex
character data twisted by one character, without epsilon factor: the denominator of the pair
L-factor of `(ds, [μ])` at `z` divided by the denominator of the pair L-factor of the inverse
characters at `1 - z`. -/
def complexTwistGammaQuotient (ds : List ComplexCharacterData) (μ : ComplexCharacterData)
    (z : ℂ) : ℂ :=
  (complexPairLFactor ds [μ]).denominator z /
    (complexPairLFactor (ds.map ComplexCharacterData.inv) [μ.inv]).denominator (1 - z)

/-- **Isolation of one complex place by twists of large weight.** Let `V` be a finite set, `v`
a point of `V`, and `A`, `B` two families of lists of complex character data indexed by `V`.
Suppose that for every natural number `N` there are characters `μ u` (`u ∈ V`) with exponent
`0`, with weight at least `N` at `v` and weight at least twice the weight at `v` at every other
point, such that at every `s : ℂ` the sum over `u` of the orders at `s` of
`complexTwistGammaQuotient (A u) (μ u)` equals the same sum for `B`. Then the `z` exponents of
the characters in `A v` and in `B v` agree up to order, and so do their `z̄` exponents. -/
def ComplexWeightTwistIsolationStatement : Prop :=
  ∀ (V : Type uV) [Fintype V] (v : V) (A B : V → List ComplexCharacterData),
    (∀ N : ℕ, ∃ μ : V → ComplexCharacterData,
      (∀ u, (μ u).exponent = 0) ∧ (N : ℤ) ≤ (μ v).weight ∧
        (∀ u, u ≠ v → 2 * (μ v).weight ≤ (μ u).weight) ∧
        ∀ s : ℂ,
          ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (A u) (μ u)) s =
            ∑ u, meromorphicOrderAt (complexTwistGammaQuotient (B u) (μ u)) s) →
      ((A v).map ComplexCharacterData.zExponent).Perm
          ((B v).map ComplexCharacterData.zExponent) ∧
        ((A v).map ComplexCharacterData.zBarExponent).Perm
          ((B v).map ComplexCharacterData.zBarExponent)

end Langlands.LocalFactor.Archimedean
