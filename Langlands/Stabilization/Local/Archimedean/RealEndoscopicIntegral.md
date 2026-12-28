# The compact integral on real K-space distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.6.10, pp. 1099–1100, defines the ordinary compact integral by components
and the endoscopic one by decomposition into transfers. For independence of
the decomposition the text refers to the argument of II.1.15.
`RealEndoscopicIntegralStatement` applies that argument in the form of
`Weighted.PresentationStatement` and reduces comparison to individual
transfers by `Weighted.SingleTransferStatement`.

Let `A` and `C` be the Levi and ambient orbital test systems. Use fixed Haar
coordinates throughout. `RealComponent` supplies one projection of the
orbital distribution, the matching test restriction and a compact integral
on the component, with descent to the test quotient. `realComponentSum` is
the sum over Levi components of these ordinary compact integrals. The
component integrals start with the normalized `weightedJ` pairing of
`RealIntegralNode`.

For each relevant elliptic datum `i`, `E i` gives the Levi transfer and
`U i` models the stable orbital distributions regular relative to the ambient
space. `RealIntegralDatum.row` is `realFirstIntegral` for the associated
family, with the distributions in coordinates on its common orbital span.
The maps `dist` are given on full duals by auxiliary linear extension. Only
their restrictions to the specified distributions matter for the comparison.
The systems, regular subspaces, coordinate maps and their intended geometric
interpretations are data. For application to arbitrary lifts of transferred
tests one uses descent of the stable rows as in `RealFirstIntegralStatement`.

Assume the results on the first and stable integrals listed in the statement.
For the sum $T$ of dual Levi transfers assume the presentation of its kernel
by the relations `weightedRelations` in the sense of containment in their
span. The individual forms vanish on the irrelevant inductions, have the
same descent expansion at every placement of a relevant induction and have
weighted summands permuted by the automorphisms of the inducing space. These
are explicit hypotheses on the real data.

There exists a linear map $G$ to the ambient dual with

$$G(Tq)=\sum_i {}^c I^E(M'_i,q_i,\cdot).$$

It is unique on the range of $T$, which models the regular orbital space in
IX.6.10. Thus the formula holds for every presentation there. Equality with
the ordinary component sum on this range is equivalent to equality for each
single stable transfer. The comparison itself requires further input as in
IX.7.4.
