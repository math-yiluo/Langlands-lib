# Equivalent data and the relative transfer factor of an inner form

`Weil.InnerFormRelativeFactorEquivalenceCharZeroStatement` states the
last paragraph of Langlands–Shelstad, *On the Definition of Transfer
Factors* (1987), §4.4, p. 34, for the relative factor of §3.7. The convention
is $Q_1 Q_2^{-1}\langle\operatorname{inv}_{12},s_U\rangle$ with
$Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$ as in `InnerForm`.

The field is nonarchimedean of characteristic zero. The endoscopic extension
is presented as an L-group. We fix the quasi-split group $G$, the inner
form $G'$, the geometric twist $\psi:G'\to G$, the endoscopic group $H$,
the pinned group-side data and the two matching pairs. Both points in
$G'(F)$ must be strongly regular. The values on the two sides may use
separate cochains realizing $\psi$ and separate witnesses for **all**
auxiliary choices, including the two presentations of the quotient torus.
As in `WeilInnerFormCharZero`, the proposition compares existing values.

For $x\in\widehat G$, `D.IsEquivalence D' x` requires
$x\mathcal H x^{-1}=\mathcal H'$ in the matrix L-group and
$xsx^{-1}=z s'$ with $z\in Z(\widehat G)$. The fixed Weil transfer data
are assumed on the first side. For the second value the dual embedding
$j_H$ and both sections $s_0,s_H$ are transported by $\operatorname{Int}(x)$,
as in `WeilDatumEquivalence`. The result asserts equality of the relative
values. The relevance of centrality is that the two restrictions to the
simply connected preimage tori in the definition of $s_U$ are insensitive
to a central multiple. The saturation condition of §3.4 uses only the
maps of cocharacter lattices. The two Weil sections must be transported
together to compare the cocycles defining $\Delta_{III_2}$.

With `D' = D` this includes every member of `EndoscopicDatum.aut` acting
on the dual identifications in this presentation. The points of $H(F)$
are kept fixed. The statement does not assert existence of a group-side
automorphism realizing a given dual automorphism or address changes of
$\psi$ by an inner automorphism.
