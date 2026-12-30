# Normalized matching for the co-tempered packet

This is a conditional application of [PacketMatchingProof](PacketMatchingProof.md)
to [LocalAubertReference](LocalAubertReference.md) and
[LocalAubertChoices](LocalAubertChoices.md). The formulas are those of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin](https://arxiv.org/abs/2410.13504v3),
§1.6, pp. 21–22, applied in Theorem 5.4.1, pp. 102–103.

Write $E=L.\mathrm{extend}\ F\ R$ and take the packet table $B$ and transfers
$V$ of $E$ at the extension of the ambient group. `DistinguishedCharts`
requires one template with one atlas whose installation is equal to $V$.
At every co-tempered key $x$ and representative $s$, the atlas must have
the principal and ordered charts of the distinguished choice. In particular
the ordered chart uses the indicated coset in the even orthogonal case.

`Charts.OnTable` compares matching on the tests of $V$ with the two
Whittaker-normalized orbital conditions. For the first relation these
tests are a Schwartz–Bruhat test on the twisted general linear group in
group coordinates and a connected test. For the second they are a full
test supported on the component indicated by $s$ and an ordered pair of
connected tests for the chosen factors. The map from supported tests to
rational source tests is bijective. The two character identities in this
conclusion use the actual subgroup indices. `Charts.product_eq` compares
products even for two different ordered choices admitting this conclusion,
by evaluating both at the same supported ambient test.

`construct_with_charts` uses Hypothesis 5.1.1, principal reduction,
stage geometry and the reference tests. The ordered descent is
`orderedAubert`. The construction supplies the joint packet, prescribed
pairing, multiplicity freedom and the row identities. `assigned_geometry`
provides `TrivialEndpoint` on this very table, accounting for split
$\mathrm O(0)$ in the conversion from rows to points. `Atlas.distinguished`
then uses the two chart comparisons, retaining the actual charts when
expressing them in the test spaces of the installed table. Connected
tests restrict bijectively to tests of each identity subgroup.

For other ordered choices `Atlas.atLift` uses the row identity with the
selected entry and `Atlas.prescribed` transports this calculation across
the installation equality via `Atlas.allChoices`. These lemmas require
both chart coverage and the corresponding row identities. The distinguished
calculation alone does not supply them for arbitrary twists. The geometric
identifications, the pinning and transfer factor data in the charts and
the existence of matching transfers are separate realization issues.
