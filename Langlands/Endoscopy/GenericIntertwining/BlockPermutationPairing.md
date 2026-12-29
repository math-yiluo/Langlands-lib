# Isometry for the normalized GL permutation operator

Let the inducing blocks be irreducible tempered representations over a $p$-adic field. Use an invariant positive form $b$ on the inducing tensor at zero. For a permutation $w$, `permutedPairing` integrates the form applied to the two values of target sections after bringing their tensor factors back to source order. The integral uses the restriction to the maximal compact subgroup of an s-finite left invariant ambient measure finite on compact sets.

`Operators.normalized_isometry` proves that for any `IsNormalizedValue` $A$ at zero, this pairing of $Af$ and $Ag$ equals the integral of $b(f(k),g(k))$ on the same subgroup. `Operators.jacquetValue_isometry` gives the result for the operator with the additional correction used in the Jacquet identity.

## Proof

1. For each inversion, apply `unitaryPairFactorConjugationProof` to the inducing blocks, which are unitarizable by temperedness. `PairTable.swap` presents the dual pair in the required order. The spectral point at 1 is real, so the shifted reciprocal polynomials evaluate to conjugate numbers. Conjugation therefore inverts the ratio, and hence the entire inversion product. Nonvanishing gives `residual_norm`.
2. `fromPermuted_eval` exhibits the common-Levi target value as the tensor reindexing at a translated argument. The chosen lift belongs to the maximal compact subgroup. Left translation preserves the restricted integral, as is seen by extending the integrand by zero. This gives `permutedPairing_eq`.
3. Apply `regular_isometry` to the source sections and use `regularDirect_apply` to identify the corrected map. Realize a prescribed normalized value by `Operators.of_value` and cancel the correction using conjugate linearity in the first variable and linearity in the second.

## Origin

AGIKMS v3 (arXiv:2410.13504), §1.7, pp. 24–25, fixes the Weyl operator conventions. The comparison in Theorem 1.8.1, p. 27, and the GL scalar of §2.4 motivate separating the correction. This compact isometry is a consequence of the block adjunction and pair conjugation results. It does not assert that the correction equals 1 without the additional matching conditions used for Whittaker preservation.
