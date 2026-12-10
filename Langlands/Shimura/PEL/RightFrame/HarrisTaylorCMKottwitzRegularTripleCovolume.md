# The counting covolume of a regular triple

`RegularTripleCovolumeStatement` compares the adelic counting covolume of a
reference centralizer with the finite counting covolume in
`RegularTripleOrbitalData`. It assumes the reference centralizer has a
compact real slice and a finite counting quotient. A
`RegularCentralizerTransport` to the rational element of the triple must
carry the reference Haar factors at \(p\) and away from \(p\) to their
counterparts in the triple. The reference adelic covolume then equals the
reference real slice mass times the finite counting covolume of the triple.

The proof `regularTripleCovolume` obtains a Haar instance for the reference
away factor by pulling the triple's away centralizer Haar back along the
transport. This factor is sigma finite. Indeed, the local splitting embeds
it in the second countable finite adelic group by using the identity at
\(p\), and the projection from the split product gives local compactness.
`splitFiniteCentralizerMeasureTransport` now combines the two pushforward
equalities into one for the full finite measure.
`finiteCentralizerCovolumeTransport` identifies the finite quotient masses,
and `sliceCovolumeFactorization` expresses the reference adelic quotient
mass as the product of its real and finite factors.

This identity gives the compact real factor in the comparison between
the finite centralizer coefficient in Kottwitz's point count
(J. Amer. Math. Soc. **5** (1992), (19.5), pp. 441–442) and the adelic
coefficient of the Lefschetz geometric term (Invent. Math. **108** (1992),
§5, pp. 661–663). It is derived from the counting quotient formulas above.
