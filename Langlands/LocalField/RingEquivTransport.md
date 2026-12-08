# Valuations along homeomorphic ring isomorphisms of local fields

This module is an internal tool. It contains no literature assertion: it records
that the valuation data of a nonarchimedean local field (Mathlib's
`IsNonarchimedeanLocalField`) is determined by its ring structure and topology,
so that a ring isomorphism `e : F ≃+* F'` which is a homeomorphism (`e` and
`e.symm` continuous) preserves it. The two fields may lie in different universes.

## Statements

- `valuation_lt_one_iff_tendsto_pow`: in a nonarchimedean local field,
  `valuation F x < 1` holds exactly when `x ^ n → 0`.
- `valuation_le_one_iff_forall`: in any field with a valuative relation,
  `valuation F x ≤ 1` holds exactly when `valuation F (x * y) < 1` for every `y`
  with `valuation F y < 1`.
- `valuation_eq_of_isEquiv_of_surjective`: two equivalent valuations of a field
  with values in `ℤᵐ⁰` that are both surjective are equal.
- For `e` as above: `valuation_lt_one_map_iff`, `valuation_le_one_map_iff` and
  `valuation_le_map_iff` (`v(e x) ≤ v(e y) ↔ v(x) ≤ v(y)`);
  `semilinearValuationCompatible`, the hypothesis
  `LocalClassFieldTheory.SemilinearValuationCompatible F F' e` of the semilinear
  naturality of the local Artin map in the NYLL library;
  `normalizedMultiplicativeValuation_map` and `ord_map` for the normalized
  valuation `FML.normalizedMultiplicativeValuation` and the order `FML.ord`;
  `ringOfIntegersEquiv`, the induced ring isomorphism of the rings of integers
  `FML.ringOfIntegers`; `residueCardinality_eq`; and
  `residueNormalizedAbsoluteValue_map`, saying
  `|e x|_{F'} = |x|_F` for the residue-normalized absolute values.

## Proofs

If `valuation F x < 1`, then for each neighbourhood `{y | v y < γ}` of `0`
some power of `v x` lies below `γ` because the value group is multiplicatively
archimedean (Mathlib's instance for rank at most one), so `x ^ n → 0`. If
`valuation F x ≥ 1`, no power of `x` lies in the neighbourhood `{y | v y < 1}`.
For the second criterion, if `valuation F x > 1` then `y = x⁻¹` violates it.

Since `e` is a homeomorphism and a ring isomorphism, it preserves the
convergence `x ^ n → 0`, hence `v < 1`, hence by the second criterion `v ≤ 1`,
and therefore the order `v(x) ≤ v(y)` (compare `v(x / y)` with `1` when
`y ≠ 0`). This is the equivalence of `valuation F` with the comap of
`valuation F'` along `e`, which is what `SemilinearValuationCompatible`
unfolds to.

For two equivalent surjective valuations `w₁`, `w₂` to `ℤᵐ⁰`, choose `π` with
`w₁ π = exp (-1)` and `z` with `w₂ z = exp (-1)`. Every element of `ℤᵐ⁰` below
`1` is at most `exp (-1)`; with the equivalence this forces `w₂ π = exp (-1)`.
For `x ≠ 0` with `w₁ x = exp k`, `w₁ (x * π ^ k) = 1`, so
`w₂ (x * π ^ k) = 1` and `w₂ x = exp k`. Applied to the comap along `e` of the
normalized valuation of `F'` and to the normalized valuation of `F` (both are
the valuation followed by Mathlib's order isomorphism
`IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt`, so they are equivalent
and surjective), this gives `normalizedMultiplicativeValuation_map`, and
`ord_map` follows from `FML.ord_of_ne_zero`.

Because `e` preserves `v ≤ 1`, it restricts to a ring isomorphism of the rings
of integers, which induces an isomorphism of residue fields
(`IsLocalRing.ResidueField.mapEquiv`); their cardinalities agree. The
absolute value of a nonzero `x` is `q ^ log (normalizedMultiplicativeValuation F x)`
with `q` the residue cardinality (`residueNormalizedAbsoluteValue_of_ne_zero`),
and both factors are preserved.
