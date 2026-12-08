# Change of additive character for Shahidi's local coefficient

`leviShahidiLocalCoefficient_change` transports the coefficient from `ψ` to
`ψ(a ·)` with all three measures fixed. For ranks `M, N` the multiplier is
`ω₁(a)^N ω₂(a)^(−M) X^(MN ord(a))`, with `X = q^(−s)`.

For fixed Whittaker functionals, the proof translates them by the rankwise
diagonals. On pure tensors the factors of the Levi action cancel those
translations up to the central character of the scaled block. The equality
then extends by tensor product induction. Moving the full diagonal through
the Weyl and radical factors and changing rectangular variables gives the
original and swapped Jacquet integral transformations. Their central-character
multipliers are `ω₂(a)^(−M)` and `ω₁(a)^(−N)`, respectively. The ratio of their
other factors is `X^(MN ord(a))` by `jacquetWeight_change`.

The proof applies the original local-coefficient relation to the right translate
of a source vector by the full diagonal. The intertwining integral for the
vector is obtained by translating the corresponding target vector back. Its
weak integrals are checked at each group element, and the two transformed
Jacquet values satisfy the relation with the stated multiplier. The inverse
right translation also transports a vector whose original Jacquet integral is
nonzero. The monomial is nonzero and regular at every spectral point, so these
relations hold on the original right half-plane. The equivalences of functional
spaces give the result for every admissible choice of nonzero functionals.

The argument uses Shahidi's local-coefficient relation on printed p. 68 of
Shahidi 1984, `shahidi-1984-fourier`, SHA-256
`a10d5c605d94d4e85d0e5f453d6a8c233d91e3cb60d538f430d8ad900cbb6b29`.
The diagonal translation of the functionals is the one in JPSS 1983, §2.1,
printed p. 385, `jpss-1983-rankin-selberg`, SHA-256
`d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`.
