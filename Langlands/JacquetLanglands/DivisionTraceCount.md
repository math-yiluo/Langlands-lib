# Counting division representations with a matching trace identity at one place

The module `Langlands.JacquetLanglands.DivisionTraceCount` proves a grouping lemma for traces of
representations of the units of a division algebra and the one-place count
`exists_jacquetLanglandsPartner_of_matching_trace_sum`.

## Declarations

- `trace_eq_of_equiv`: equivalent finite-dimensional representations of `Dˣ` have the same trace
  at every element (conjugation invariance of the trace).
- `sum_class_eq_zero_of_traceSum`: if a linear combination `∑ x, a x · tr τ_x(g')` of the
  traces of finitely many irreducible finite-dimensional representations `τ_x` of `Dˣ` vanishes
  at every element corresponding to a regular elliptic element of `GL_n(F)`, then for every
  `x₀` the sum of the coefficients `a x` over the `x` with `τ_x ≃ τ_{x₀}` is zero. The family is
  grouped into equivalence classes and the linear independence of the characters of pairwise
  inequivalent representations (`coeff_eq_zero_of_traceSum_corresponds`) is applied to the
  class sums.
- `exists_jacquetLanglandsPartner_of_matching_trace_sum`: let `σ k` (`k` in a finite type
  containing `k₀`) be irreducible admissible representations of `Dˣ`, and `π l` (`l` in a type
  with at most one element) generic irreducible representations of `GL_{r+1}(F)` with unitary
  central characters. Suppose that for all matching pairs of an elliptic test `f` and a regular
  test `f'`, `∑ k, tr σ k (f') = (-1)^r ∑ l, tr π l (f)`. Then, assuming the local
  correspondence `JacquetLanglandsCharZeroStatement`, every `k` equals `k₀`, and some `π l` is
  square-integrable with a Jacquet–Langlands partner `B` equivalent to `σ k₀`.

## Proof of the count

1. Every `σ k` is finite-dimensional (`irreducibleDivisionUnitsFiniteDimensional`). At
   corresponding elements `y`, `y'`, the matching tests of
   `exists_matching_tests_for_character_values` (with the trivial representation of `GL_{r+1}(F)`
   as carrier when the family `π` is empty) turn the identity into
   `∑ k, tr σ k (y') = (-1)^r ∑ l, Θ_{π l}(y)`, the values `Θ` being given by the regular
   character theorem (`ordinaryRegularSemisimpleCharacterValues_charZero`).
2. Grouping (`sum_class_eq_zero_of_traceSum`) applied to the family `σ` extended by one
   representation `B` with coefficient `-m` shows: if `∑ k, tr σ k = m · tr B` at the regular
   elements, then every `σ k` is equivalent to `B` and the family has `m` members.
3. If the family `π` were empty, the sum of the traces of `σ` would vanish, which contradicts
   step 2 with `m = 0` since `k₀` exists. If `π l` were not essentially square-integrable, its
   character would vanish on the regular elliptic set (`padicGenericEllipticCharacterVanishing`),
   with the same contradiction; a nonzero value makes it square-integrable through its unitary
   central character (`isSquareIntegrable_of_essential_of_unitaryCentralCharacter`).
4. The local correspondence gives a partner `B` of `π l`; at corresponding elements
   `Θ_{π l}(y) = (-1)^r tr B(y')`, so `∑ k, tr σ k = tr B` and step 2 with `m = 1` concludes.

## Sources

Deligne–Kazhdan–Vignéras (1984), Section B.1.c and B.1.f, printed pp. 79–81: the character
identity at a place where the algebra is a division algebra, the square integrability of the
generic factor with nonvanishing elliptic character, and the orthogonality that fixes the
multiplicities. The evaluation by small matching tests near corresponding regular elements is
`exists_matching_tests_for_character_values` of
`Langlands.JacquetLanglands.TransferInputs.DivisionCharacterLocalization`.
