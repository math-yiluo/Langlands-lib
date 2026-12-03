# Sums and translates of polynomial exponential functions

Module `Langlands.Analysis.PolynomialExponentialArithmetic`. It imports
`Langlands.Analysis.PolynomialExponentialLimitStatement`, which defines the class
`Langlands.Analysis.IsPolyExpWithin`, and the Library's modules on polynomial functions on a real
vector space, `Langlands.Global.FiniteTranslationExponentPolynomials` and
`Langlands.Global.AdelicExponentPolynomials`. Throughout, `V` is a real vector space without
topology, and `polynomialFunctions V n` (`Langlands.Global.polynomialFunctions`) is the complex span
of the products of at most `n` real-linear forms `V → ℝ`.

## Role and origin

Lapid (2011, §4, printed p. 316) works with the class `PE_{≤ l}(A)` of functions
`f(v) = ∑ₖ Pₖ(v) e^{λₖ(v)}` whose exponents `λₖ` lie in a set `A` and whose polynomial degrees
satisfy `∑ₖ (deg Pₖ + 1) ≤ l`. In Lean, `IsPolyExpWithin A l f` asks for a finite presentation
`f(v) = ∑_{k < m} P k v · exp (lam k v)` with `lam k ∈ A`, `P k ∈ polynomialFunctions V (d k)`
and `∑ₖ (d k + 1) ≤ l`.

When polynomial exponential expansions are added up or shifted, Lapid uses without comment that
the class is closed under finite sums (with the bounds added) and under translation of the
variable. This module proves these elementary closure properties. They are what is needed to sum
finitely many expansions in a shifted truncation parameter, as in the reduction module
`Langlands.Global.AdelicRelativeTruncatedLinearPairingPolyExpReduction`.

## Results

- `IsPolyExpWithin.zero`: the zero function lies in `PE_{≤ l}(A)` for every `A` and `l` (empty
  presentation).
- `IsPolyExpWithin.congr`: if `f ∈ PE_{≤ l}(A)` and `f v = g v` for every `v`, then
  `g ∈ PE_{≤ l}(A)`.
- `IsPolyExpWithin.mono_bound`: if `f ∈ PE_{≤ l}(A)` and `l ≤ l'`, then `f ∈ PE_{≤ l'}(A)`.
  (Enlarging `A` is the Library's `IsPolyExpWithin.mono_exponents`.)
- `IsPolyExpWithin.add`: if `f ∈ PE_{≤ l₁}(A)` and `g ∈ PE_{≤ l₂}(A)`, then
  `f + g ∈ PE_{≤ l₁ + l₂}(A)`.
- `IsPolyExpWithin.finset_sum`: if `s` is a finite set of indices and `fᵢ ∈ PE_{≤ l}(A)` for every
  `i ∈ s`, then `∑_{i ∈ s} fᵢ ∈ PE_{≤ |s| l}(A)`.
- `polynomialFunctions_comp_add`: if `p ∈ polynomialFunctions V n` and `h ∈ V`, then the translate
  `v ↦ p(v + h)` lies in `polynomialFunctions V n`.
- `IsPolyExpWithin.comp_add_const`: if `f ∈ PE_{≤ l}(A)` and `h ∈ V`, then the translate
  `v ↦ f(v + h)` lies in `PE_{≤ l}(A)`, with the same exponents and degree bounds.

## Proofs

**Zero, congruence, bounds.** The zero function has the presentation with no terms. The other two
statements reuse the given presentation unchanged.

**Sums.** For `add`, concatenate the two presentations (`Fin.append` of the exponents, degrees and
polynomials). The sum `∑ (d k + 1)` over the concatenation is the sum of the two separate sums
(`Fin.sum_univ_add`), so it is at most `l₁ + l₂`. For `finset_sum`, induct on the finite set:
adding one more index adds at most `l` to the bound, and `|insert a s| = |s| + 1`.

**Translates of polynomials.** For degree `0` the Library's
`polynomialDifference_eq_zero_of_mem_degree_zero` says that `p(v + h) − p(v) = 0`, so the translate
is `p` itself. For degree `n + 1` write `p(v + h) = (p(v + h) − p(v)) + p(v)`. The Library's
`polynomialDifference_mem` puts the difference in `polynomialFunctions V n`, hence (by
`polynomialFunctions_mono`) in `polynomialFunctions V (n + 1)`, and the sum stays there.

**Translates of polynomial exponentials.** For a presentation `f = ∑ₖ Pₖ e^{λₖ}`,

  `f(v + h) = ∑ₖ Pₖ(v + h) e^{λₖ(v) + λₖ(h)} = ∑ₖ (e^{λₖ(h)} Pₖ(v + h)) e^{λₖ(v)}`,

since `λₖ` is additive. The new polynomial `e^{λₖ(h)} Pₖ(· + h)` is a complex multiple of a
translate of `Pₖ`, so it lies in `polynomialFunctions V (d k)` by the previous result. The exponents
and the degree bounds `d k` are unchanged.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, printed p. 316, for the class
`PE^V_{≤ l}(A)` of polynomial exponential functions. The closure properties proved here are
elementary and are not stated separately in the source.
