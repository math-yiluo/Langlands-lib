# Whittaker comparison for complete real and complex linear flags

`glReal_comparison` and `glComplex_comparison` give the complete-flag case of the comparison in AGIKMS v3, Theorem 1.8.1(i)–(ii), in the smooth model of `ArchimedeanModels`. They apply to every rank and permutation, with a nonzero real additive scale (the trace scale for the complex coordinate), an irreducible unitary Hilbert representation of the full diagonal Levi and the indicated ordinary or twisted stabilizer. The ambient group has its Borel measurable structure. The induced representation uses the restriction to the zero Levi and the split parameter of the full representation. This split parameter is imaginary by `phaseParameter_spec`.

`FlagPair.Returns` permits equivalence with the pullback by inverse Weyl conjugation, or by the signed field twist followed by inverse Weyl conjugation. The latter expresses the twisted stabilizer by pulling both representations back along the involution of `ArchimedeanPinnedInvolution`. The field automorphism can be the identity or, over the complex numbers, complex conjugation. Both branches use the same signed Tits representative. The equivalence is a hypothesis on the inducing data. The output operator still has target the Weyl-transformed induced representation.

`PinnedComparison` asserts the common normalized value in the sense of `PositionedComparison` and records the explicit Jacquet families on the given positions. In particular Haar measures and nonzero continuous inducing forms exist. For every such measure and form, the two entire families are nonzero at all parameters and satisfy

\[
  \Omega_w(wt)\circ A=\Omega(t).
\]

`PinnedComparison.at_families` proves this identity for any supplied entire families on those cells by uniqueness. The cells use the lower unipotent character and the signed positions of `ArchimedeanGLPositions`. The normalization is specified through detected root spectra, split measures and their ground products. `PositionedComparison.value_iff` identifies the operator with the regular normalized value for matching integral data.

The proof applies `ordinary_positioned` or `twisted_positioned` with the complete labels, uses `cuspidalJacquetExistence`, and specializes the resulting equations to the base and target cells. Both specialized theorems supply the positions from the explicit two-coordinate calculations. This covers a single linear group with diagonal Levi. Comparison with separately constructed parameter-side factors, other Levi shapes and the split product with interchange are outside these results.
