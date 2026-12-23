# Co-tempered construction using the original determinant actions

`LocalSystem.construct_of_reference` gives the character stage of
`LocalAubertApplication` under Hypothesis 5.1.1 on the original row
system. It uses the geometric data of `LocalAubertGeometry` on the
extension, the two cut reductions and `Transfers.ReferenceTests` on the
initial row transfers. The latter condition is independent of the
choice of Aubert duality. This is an internal refinement of the
comparison for AGIKMS §5.4, Theorem 5.4.1.

For each simultaneously tempered and co-tempered key in the specified
field and degree range, `ReferenceTests` requires the following.

* The supported character evaluations are spanned by those of tests
  with an ordered match whose two factors admit principal preimages.
* For the full even orthogonal group, the original packet has a
  determinant action compatible with its pairing.

`splitComponentTests` gives the component decomposition used in
`Tempered.ResidualSpectrumProof` directly on the test space. An open
subgroup is clopen, so restriction preserves local constancy and compact
support. Each character is linear. This argument uses no regularity
assumption on the measure.

`overlap_of_reference` compares distributions on the generating tests
using the tempered and virtual transfer formulas. Spectral independence,
multiplicity freedom and the signed projection in `LocalPacketProjection`
recover the occurrence bijection and pairing. This works before one has
an action on the constructed packet. Both the test conditions and the
tempered input persist on the extension. The geometric data supply the
virtual comparisons on the intersection, so the original tempered
assignment agrees with the prescription there. Applying
`construct_of_hypothesis511` now gives both character relations in the
two normalizations, together with the pairing and multiplicity freedom.

`construct_of_reference_early` uses `Below` and `Early` on the original
system. `construct_of_reference1104` instead uses Hypothesis 1.10.4,
the point supplement and the trivial endpoint conditions. Both versions
retain the geometric and analytic inputs above.
