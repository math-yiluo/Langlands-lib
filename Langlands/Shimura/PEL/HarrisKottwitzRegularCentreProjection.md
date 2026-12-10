# Central projection at regular semisimple points

`regularCentreProjection` proves `RegularCentreProjectionStatement` for the
Harris real similitude group. The hypothesis gives the stable orbital formula
on regular semisimple classes and the Euler–Poincaré trace formula on
representations of central character \(\chi^{-1}\). The resulting test is
covariant by \(\chi\) under the full real centre and satisfies both formulas.

At each real place, multiplication by a point of the compact norm-one centre
scales the real-place matrix by a nonzero complex number. The roots of the
characteristic polynomial are multiplied by that scalar, an injective map,
so the roots remain distinct. This is
`isRegularSemisimple_centreNormOne_mul`.

The theorem applies the [central projection on a locus preserved by the compact
centre](HarrisKottwitzCentreProjectionOnLocus.md). The averaging transports the
stable-class measures and preserves the compact-form sign and volume. The
coefficient trace acquires a factor \(\chi(z)\) which cancels the averaging
weight. The inverse character of the spectral representation preserves its
integrated operator. For a zero complex coefficient space the proof gives the
zero test, since both formulas then have value zero.

## Source

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, registered as
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
Section 3 gives covariance under the positive split centre on printed p. 658,
and the stable orbital and packet-average trace formulas in Lemmas 3.1–3.2
on p. 659. Equation (4.1) and Lemma 4.1 on p. 660 give the trace formula
and its regrouping by stable classes. [Original article](https://doi.org/10.1007/BF02100620)
