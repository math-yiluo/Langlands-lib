# Ordered transfer and the scalar action on the original system

This is a conditional reduction of the scalar assertion of Theorem 1.10.5(2)
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3). It uses the
marked comparison of Corollary 6.5.2 and the packet induction of §7.
The order of the implications on a bounded table is internal to this
formulation.

Fix the group index $G$ and a local system $L$. Assume the packet and
tempered inputs, the tempered pairing bijections up to the degree of $G$,
triviality at the split orthogonal endpoint of degree zero, and the standard
range hypotheses. Fix standard modules on a common field, packet coordinates,
an assigned Aubert family with its sign and virtual character comparisons,
and labels equivalent to the irreducible Weil labels. `StarOrderedLemmas`
lists the comparison implications used below.

On the restriction $R$ to degree at most that of $G$, assume `OrderedSwap.Data`
for the specified models and reflections, and `ChartAnalysis` for the chosen
charts. The ordered and opposite induction arguments provide `StarOrderedInputs`
on $R$. These include ECR2 at the co-tempered keys of $G$, the product
character relation on residual packets, normalization, residual scalars,
multiplicity freeness in range and dual induction for the given rows.

With those consequences available, assume `StarPacketSteps` for the indicated
field domain and `StarOneDiagram` at every realized one-factor presentation
in range. The former allows the common mixed comparison of `StarPacketMixed`.
The latter includes the standard rows, deletions and analytic inputs on the
selected occurrence. The statement leaves the construction of both inputs
and the ordered and chart data as hypotheses.

`StarOrderedApplicationStatement` concludes the distinguished action for all
one-factor splittings in range and the scalar relation for every co-tempered
parameter of $G$, both on $L$. It makes no distributional assertion.
