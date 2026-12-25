# Single-group trace comparison at the ordered product

`orderedSingle` proves `OrderedSingleStatement`. It implements the ordinary
and reflected one-group calculations used in the proof of Lemma 6.3.1 in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets* (arXiv:2410.13504v3, §6.3, pp. 106–107).
The private lemma `compare` proves the first conclusion by cases on
`OrderedSingle.Chart`; the second conclusion applies it to the matching
relation of `OrderedSingle.Geometry`.

The common transport calculation conjugates the operator by the linear
equivalence of representations. This leaves its twisted trace unchanged.
Pullback of the target representation along the group isomorphism gives
the trace on the transported test, with the pushforward Haar measure.
The measure equality in `Chart` identifies this measure with the target
Haar measure. When the flip is zero, conjugation preserves the identity
operator, so `twistedDistribution_one` gives the required ordinary trace
and the chart already gives the matching test.

For a nonzero flip let $q$ be the standard projection, $T$ the descended
operator, $T_0$ the operator on the standard module, $e$ the comparison
of the representations and $A$ the principal extension operator. Descent
and the chart give
$$
eTq(v) = eqT_0(v) = Ae q(v).
$$
Surjectivity of $q$ and invertibility of $e$ give $eTe^{-1}=A$. The
character $\chi$ of the comparison has open kernel by local constancy,
so twisting by it preserves admissibility. After transport,
`twistedDistribution_twist_eq_weight` replaces this twist by multiplication
of the transported test by $\chi$.

The chosen position shows that the Levi presentation is proper.
`ProperInduction.gl_smaller` bounds its block dimension strictly by the
presented standard degree. `BlockImage` identifies that dimension with the
degree of the principal key, so the weak ambient bound gives a strict bound
for this key. Apply the smaller-degree ECR1 of `PacketInput` to a principal
match for the weighted test. Its connected packet value is the value of
`Generic.tableStable` on the underlying test, by expansion of the finite
sum. Pulling back by the inverse target coordinates gives the match in the
chart and preserves this value.

Finally the descent equality identifies the wrap automorphism in
`LeviCycles.wrap` with the one used in `Geometry`. Keep the shift, wrap,
measures and weights of `Geometry` and apply the first conclusion with its
orbital matching relation. This gives every clause of `HasSingleTransfer`.
