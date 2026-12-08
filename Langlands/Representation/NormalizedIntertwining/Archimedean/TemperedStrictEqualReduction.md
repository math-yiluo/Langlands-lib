# The strict and equal cases of tempered nonvanishing

`TemperedStrictNonvanishing` asserts nonvanishing of every regular normalized
value when all real inversion differences are positive.
`TemperedInjectivityOnEqualInversions` asserts injectivity of every regular
normalized value when all real inversion differences are zero. Both properties
refer to irreducible admissible tempered blocks.

`temperedHolomorphyFor_of_strict_and_equal` also assumes the normalized
cocycle and holomorphy on the closed inversion cone. By the longest-permutation
reduction it suffices to show nonvanishing for the reversal permutation `w`
at a tuple `s` with weakly decreasing real parts. Let `ρ` sort the real parts
in ascending order, preserving the original index order in each tie. Then
`q = ρ⁻¹` has only strict real inversion differences at `s`. For any inversion
`(i,j)` of `v = wρ`, the inequalities `i < j` and `ρ i < ρ j` follow from
the inversion condition. The ascending order of the sorted tuple and the
descending order of the original tuple give opposite inequalities between
the real parts at `ρ i` and `ρ j`. Thus `v` has zero real inversion differences
at `q s`. Since `v q = w`, the cocycle expresses any regular value of `w`
as the product of the injective value of `v` and the nonzero value of `q`.

`normalizedValue_revPerm_ne_zero_of_strict_and_equal` proves this longest-permutation
step for a fixed irreducible admissible family with weakly decreasing real parts.
It uses the normalized cocycle, closed-cone holomorphy for its reorderings, strict
nonvanishing for the original family, and injectivity on equal inversions for the
reorderings.

The split into strict and equal factors comes from C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1 (2), printed pp. 608–609. The proof uses stable sorting to make
the factorization explicit. The strict input applies to the inversions of
the factor in its original block shape. Source ID
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
