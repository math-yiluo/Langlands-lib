# Central projection on semisimple stable classes

`exists_centrallyCovariant_with_stableOrbitalValues_and_traces` starts
with a smooth real test having compact support on the norm-one group
and covariance by a character \(\chi\) on the positive split centre.
The finite-dimensional coefficient representation has central
character \(\chi\) on the full real centre. For a fixed Haar measure
on the norm-one group, the input test satisfies the stable orbital
formula and has integrated trace \(\operatorname{EP}(P)/N\) on each
real representation \(P\) of central character \(\chi^{-1}\), with
the quotient interpreted in \(\mathbb C\). The theorem produces a
test with full central covariance and the same two formulas.

The proof applies `exists_centrallyCovariant_with_stableOrbitalValuesAt_and_traces`
to the semisimple locus. Multiplication by a compact central element scales
each real-place matrix and preserves semisimplicity. The pointwise stable
orbital equality, combined with orbital integrability for smooth test
functions on semisimple orbits, gives `HasStableOrbitalValues`.
[Central projection on a locus preserved by the compact centre](../HarrisKottwitzCentreProjectionOnLocus.md)

## Source

R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, registered as
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
Section 3 gives covariance under the positive split centre on printed p. 658,
and the stable orbital and packet-average trace formulas in Lemmas 3.1–3.2
on p. 659. Equation (4.1) and Lemma 4.1 on p. 660 give the trace formula
and its regrouping by stable classes. [Original article](https://doi.org/10.1007/BF02100620)
