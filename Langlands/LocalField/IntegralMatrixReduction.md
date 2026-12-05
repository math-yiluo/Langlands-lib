# Integral matrices over a valued field and their reduction

The module `Langlands.LocalField.IntegralMatrixReduction` (namespace
`Langlands.IntegralMatrixReduction`) collects elementary facts about square matrices over a
field `F` with a valuation (`ValuativeRel F`) whose entries lie in the valuation ring `𝒪[F]`,
and about their entrywise reduction to the residue field. It reuses the residue map
`AffineGeneric.resOf : F → AffineGeneric.Residue F` of the module
`Langlands.Representation.AffineGeneric.Radical`. That map sends an integral element to its
residue class and every other element to `0`.

## Definitions

- `IsIntegralMatrix M`: every entry `M i j` has valuation at most `1`.
- `IsSmallMatrix M`: every entry has valuation less than `1`, so it lies in the maximal ideal.
- `toInteger M hM`: the matrix `M` read over `𝒪[F]`, for `hM : IsIntegralMatrix M`.
- `reduce M := M.map resOf`: the entrywise reduction, a matrix over the residue field.

## Results

- Closure properties: `IsIntegralMatrix` holds for `1` and is stable under `+`, `-`, negation
  and products. `IsSmallMatrix` is stable under `+`, `-` and negation, and absorbs products with
  integral matrices on either side (`IsSmallMatrix.mul_integral`, `IsIntegralMatrix.mul_small`).
  For scalars, `IsSmallMatrix.smul_integral` gives `c • M` small when `M` is small and
  `v c ≤ 1`, and `IsIntegralMatrix.smul_small` gives `c • M` small when `M` is integral and
  `v c < 1`. `IsIntegralMatrix.of_small_sub`: if `M - N` is small and `N` integral, then `M`
  is integral. `IsSmallMatrix.trace` (`v (tr M) < 1`) and `IsIntegralMatrix.trace`
  (`v (tr M) ≤ 1`) bound the valuation of the trace.
- Reduction is multiplicative on integral matrices (`reduce_mul`), sends `1` to `1`
  (`reduce_one`), and does not see small perturbations: `reduce_eq_of_small_sub` gives
  `reduce M = reduce N` when `M - N` is small and `N` integral.
- Determinants: for integral `M`, `det_le_one` gives `v (det M) ≤ 1` and `resOf_det` gives
  `resOf M.det = (reduce M).det`. If moreover `(reduce M).det ≠ 0`, then
  `valuation_det_eq_one` gives `v (det M) = 1`, and `isIntegralMatrix_inv` shows that `M⁻¹` is
  integral. The proof writes
  `M⁻¹ = (det M)⁻¹ • adjugate M`; the adjugate is integral by `isIntegralMatrix_adjugate`.
- Characteristic polynomials: `charpoly_eq_map` and `charpoly_reduce` express `M.charpoly` and
  `(reduce M).charpoly` as images of the characteristic polynomial of `toInteger M hM` over
  `𝒪[F]`.
- `irreducible_charpoly_of_reduce` (for `F` a nonarchimedean local field): if `M` is integral
  and `(reduce M).charpoly` is irreducible over the residue field, then `M.charpoly` is
  irreducible over `F`. The characteristic polynomial over `𝒪[F]` is monic with irreducible
  reduction, hence irreducible (`Polynomial.Monic.irreducible_of_irreducible_map`). Since
  `𝒪[F]` is integrally closed with fraction field `F`, it stays irreducible over `F` (Gauss's
  lemma, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`).
