# Reading the tempered packet from isolated counts

This is an internal calculation for [isolated spectral coefficients](../Classification/ProvisionalPacket.md)
and the [comparison of presentations](PacketReturnStatement.md). The packet
conventions are those of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.5–1.6 and 1.10. The analytic isolation identities, divisibility and
assignment of the packet are hypotheses.

## Occurrence fibers

For an isolation `E`, a component character $\chi$ and an irreducible
label $\pi$, let $n_{\chi,\pi}$ be the spectral count and $d_\chi>0$ the
auxiliary factor. Given `E.Assigned`, `Isolation.fiber` identifies the
occurrences of $\pi$ in the table with pairs consisting of a character and
an index in a set of size $n_{\chi,\pi}/d_\chi$. The proof restricts the
assignment and enumeration equivalences to the label fiber. An index in a
nonempty set of copies implies that the count is positive by `Isolation.scale`,
which supplies the support condition for the inverse map.

Taking cardinalities gives `Isolation.multiplicity`. In particular,
`Isolation.free_iff` characterizes multiplicity freeness by
$$
  \forall\pi,\qquad \mathrm{total}(\pi)=
    \sum_\chi n_{\chi,\pi}/d_\chi\leq 1.
$$
The bound includes coincidences between labels from different characters.
By divisibility, a nonzero count gives a first copy. Thus `Isolation.component_iff`
identifies component temperedness of every member with the same test on
the union of the spectral supports.

## Character and intertwining relations

`Isolation.assigned_distribution` reindexes the Fourier inversion formula
by the assigned occurrences, preserving both labels and pairings.
`Provisional.Comparisons` asks for the principal and ordered matching
identities with the provisional values. Given these and the presentation
test, `Comparisons.character` obtains the two character relations. Pairing
values are signs by the exponent-two character lemma.

`Transfers.Operators.alir_of_whole` uses `PacketReturnStatement` with the
identity presentation distinguished. The hypotheses on `Presentations`
then exclude any positive-length presentation. The labels agree with the
table pairing by the length-zero clause. The resulting trace equality
on all tests combines with ECR2 on supported tests to give the local
intertwining relation. This deduction does not require a multiplicity
assumption on the target packet.
