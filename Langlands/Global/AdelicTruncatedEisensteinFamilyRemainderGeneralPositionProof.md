# The truncated Eisenstein family remainder in general position

The theorem `Langlands.Global.localTruncatedEisensteinFamilyRemainderGeneralPosition`
proves that \(J(T)-M(T)\) is polynomial exponential on the specified translated
chamber. For a fixed compact parameter set, the finite set of nonzero real parts,
the bound on the imaginary parts and the degree-plus-one budget are uniform over
the parameter pairs outside \(Z\) with nonvanishing main-term denominators.
[Precise statement](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement.md)

The Lean proof applies `localTruncatedEisensteinFamilyRemainderGeneralPositionReduction`
to `Langlands.Analysis.polynomialExponentialLimit` and proofs of
`RegularizedTruncatedInnerProductBasicStatement`,
`RegularizedTruncatedInnerProductAlternatingSumStatement`,
`RegularizedTruncatedInnerProductPolyExpStatement` and
`LocalTruncatedEisensteinFamilyMainTermSplittingStatement`.
[Reduction proof](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionReduction.md)

The reduction uses the splitting of the constant terms and the regularized
pairing identities to write \(J(T)=J_1(T,\omega)+J_2(T,\omega)\) along a sequence
of imaginary twists \(\omega\) approaching zero outside the singular hyperplanes.
The splitting gives the main-part values at zero, whose signed sum is \(M(T)\).
The basic properties of the pairings give continuity at these values. The three
cross terms for each parabolic in \(J_2(T,\omega)\) have bounded polynomial
exponential representations by Lemma 5 (2). The splitting controls their real
parts and the imaginary contributions from the untwisted exponents. The reduction
adds a bound for the imaginary shifts due to the twist and applies Lemma 1 to
pass the resulting representation to \(J(T)-M(T)\).

This is the first limit in E. Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
§7, pp. 323–324, using Lemma 1 (p. 316), Lemma 5 (p. 321), and the
constant-term decomposition and exponent control in §6, pp. 322–323.
The registered source is `lapid-2011-asymptotic-inner-product-truncated-eisenstein`.
