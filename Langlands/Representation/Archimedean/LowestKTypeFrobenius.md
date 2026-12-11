# Frobenius reciprocity with the value at the identity

Module: `Langlands.Representation.Archimedean.LowestKTypeFrobenius`, namespace
`Langlands.Archimedean.LowestKType`.

The Library's `complexJacquetFrobenius` (module `ComplexJacquetFrobeniusProof`) turns a nonzero
Jacquet functional `ℓ` on a `(𝔤𝔩_n(ℂ), U(n))`-module into a nonzero embedding into a complex
standard module. The embedding is `w ↦ f_w = frobeniusFunction ρ ℓ l a w`. This module records
that `f_w(1) = ℓ(w)`.

## Results

* `frobenius_with_value`: let `(ρ, π)` be a `(𝔤𝔩_n(ℂ), U(n))`-module, and let `ℓ ≠ 0` be a
  Jacquet functional with exponents `a` and weights `b` (`IsComplexJacquetFunctional n π ℓ a b`).
  Then there are characters `d : Fin n → ComplexCharacterData` with
  * `2 t_j + (n - 1) - 2 j = a_j`, where `t_j = (d j).exponent`, and
  * `i · (d j).weight = b_j`,

  and a `(𝔤𝔩_n(ℂ), U(n))`-embedding `B` (`IsComplexStandardEmbedding`) into the `U(n)`-finite
  functions of `complexStandardModule n (List.ofFn d)` with `(B w)(1) = ℓ(w)` for every `w`.
* `exists_intertwining_of_jacquet`: let `ds`, `es` be lists of characters with
  `es.length = n`, and let `ℓ ≠ 0` be a Jacquet functional on the `U(n)`-finite functions of the
  standard module of `ds`, with the exponents and weights of `es` (`listExponent`,
  `listWeight`). Then there is an intertwining map
  `S : X(ds) → X(es)` (`IsComplexStandardIntertwining`) with `(S v)(1) = ℓ(v)` for every `v`.

## Proof

* `frobenius_with_value` repeats the construction inside the Library's proof of
  `complexJacquetFrobenius`. `IsComplexJacquetFunctional.exists_weight` gives integral weights
  `l`, and `d j = characterOfParams (l j) ((a_j - (n - 1) + 2 j)/2)`. The map `B` is
  `w ↦ frobeniusFunction ρ ℓ l a w`, which lies in the `U(n)`-finite functions of the standard
  module and intertwines the actions. The two facts used are:
  * `frobeniusFunction_mul_unitary` and `rightDerivative_frobeniusFunction`;
  * `frobeniusFunction_eq` at `g = 1`, which gives `(B w)(1) = ℓ(w)`.
* `exists_intertwining_of_jacquet`: the characters `d` of `frobenius_with_value` have the
  weights and exponents of `es`, so `List.ofFn d = es` (`eq_of_params`, `ofFn_get_eq`). The
  embedding is then an intertwining map (`intertwining_of_embedding`).

## Provenance

Frobenius reciprocity for principal series: `(𝔤, K)`-maps into the standard module induced from
a character of the Borel subgroup correspond to Jacquet functionals with that character. The
Library's `complexJacquetFrobenius` states and proves it; this module only adds the value at the
identity. No literature statement is claimed for it.
