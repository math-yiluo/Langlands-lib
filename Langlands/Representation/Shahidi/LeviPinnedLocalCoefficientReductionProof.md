# The self-dual normalization of Shahidi's local coefficient

`Langlands.Shahidi.leviPinnedLocalCoefficientReduction` proves
`Langlands.Shahidi.LeviPinnedLocalCoefficientReductionStatement` for the
field and representation universes `uF` and `uV`. Its premises are the uniform
comparison and one evaluation with self-dual measures for each pair of ranks
at conductor zero.

At conductor zero, `leviPinnedLocalCoefficient_conductorZero` applies Haar
uniqueness and uses the evaluation pair to fix the scale of the intertwining
measure. A common rescaling of the two Jacquet measures cancels in the
coefficient equation. The product dimensions agree in the two block orders,
so the result applies to every pair of positive ranks.

For any given character `ψ`, the proof writes `ψ(x) = ψ₀(a x)` with `ψ₀` of
conductor zero. It takes a measure self-dual for `ψ₀` and transports genericity to
`ψ₀` to apply the conductor-zero result. The fixed-measure coefficient changes
by `ω₁(a)^N ω₂(a)^(−M) X^(MN ord(a))`, with `M = m+1`, `N = n+1` and
`X = q^(−s)`. The self-dual measure for `ψ` is `|a|^(1/2)` times that for `ψ₀`.
In each rectangle this multiplies the measure by `|a|^(MN/2)`. The Jacquet
scalings cancel and the intertwining scaling contributes `|a|^(−MN/2)` to
the coefficient.

The Gelfand–Kazhdan equivalence realizes the smooth contragredient of the
second representation by inverse transpose. The proof transports genericity
and the inverse central character along this equivalence. The published
`genericGamma_characterChange` then transforms the symmetric pair gamma factor
by the same monomial as the self-dual coefficient. Multiplying both sides by
that monomial preserves the central-character sign in the comparison.

Shahidi 1984, printed p. 68 and Theorem 5.1 on printed p. 103, gives the
coefficient relation, independence of the normalized measures, and the
comparison with the pair gamma factor. The source is `shahidi-1984-fourier`,
SHA-256 `a10d5c605d94d4e85d0e5f453d6a8c233d91e3cb60d538f430d8ad900cbb6b29`.
JPSS 1983, §2.1 on printed p. 385, supplies the diagonal translation of
Whittaker functionals. The source is `jpss-1983-rankin-selberg`, SHA-256
`d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`.
