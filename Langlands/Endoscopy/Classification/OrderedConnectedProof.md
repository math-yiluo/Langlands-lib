# Connected packet operators and standard cuts

`orderedConnected` proves [OrderedConnectedStatement](OrderedConnected.md).
The starting point is the signed expansion of `RationalChart.inner_eq` in
[LocalRationalAubert](LocalRationalAubert.md). We transport each summand to
the packet group before comparing the two finite sums.

## Measures and tests

Write \(e:G(k)\simeq L\) for the chart and \(\iota:H\to L\) for the
inclusion of the acting subgroup. Since every element belongs to \(H\),
\(\iota\) is a topological group isomorphism. `Cut.measure` pulls the
Haar measure \(\mu_L\) back along \(\iota\). Pushing it forward again
gives the restriction of \(\mu_L\) to the range of this measurable
embedding, hence all of \(\mu_L\). Thus for \(j=e^{-1}\circ\iota\),
\[
 j_*(\texttt{Cut.measure})=(e^{-1})_*\mu_L=\texttt{D.pointMeasure e},
 \qquad (f|_H)\circ j^{-1}=f\circ e.
\]
The right side of the test identity is exactly `Change.test` for
`D.change e hc`. This fixes the normalization for the character comparison.

## Transport of one summand

Let \(A\) be the chosen model of the rational label of \(\pi\).
`Change.model_label` identifies \(A\) with the pullback of the packet
model along \(e\). Pull back along \(e^{-1}\), cancel the inverse
pullbacks by `pullbackSymmIso`, and restrict along \(\iota\). The result
is an isomorphism \(j^*A\simeq\pi|_H\), where the right side is `Cut.model`.

For a cut \(p\) and its corresponding root subset \(I\), `StandardCuts`
identifies the parabolics, Levis and unipotent radicals under \(j\).
The normalized functor isomorphisms in
[GroupTransport](../../Representation/Aubert/General/GroupTransport.md) give
\[
 j^*(i_{P_I}r_{P_I} A)
 \simeq i_{P_p}\big((j|_{M_p})^*r_{P_I} A\big)
 \simeq i_{P_p}r_{P_p}(\pi|_H).
\]
The first map is `inductionIsoApp`. The second applies normalized induction
to `jacquetIsoApp` followed by the Jacquet functor on the model isomorphism.
`JacquetLanglands.distribution_comp_continuousMulEquiv` changes variables
in the distribution character, and `Character.distribution_eq_of_equiv`
identifies the resulting character on \(f|_H\) with `Cut.inducedTrace` on \(f\).

## Signs and packet keys

After evaluation on an arbitrary test, `Fintype.sum_equiv` uses the
bijection \(p\mapsto I\) in `StandardCuts`. The equality of `C.rank p`
with the rational character rank of the Levi for \(I\) identifies the two
signs once integer scalar multiplication on \(\mathbb C\) is written as
multiplication by the cast integer. This proves
\((D.\mathrm{atGroup}\ e\ hc).\mathrm{inner}\ \pi=C.\mathrm{alternating}\ \pi\)
as distributions.

At a key of kind different from `evenO`, `PacketTable.Operators.models`
selects the chart model and `PacketTable.acting` selects the distinguished
subgroup. `B.Y.connected` makes this subgroup full. The equality on all tests
therefore implies `Models.Induction` for every representative \(s\), without
needing to use the support hypothesis on the test.
