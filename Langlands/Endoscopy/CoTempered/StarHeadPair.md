# Deleting the two ends of a segment

`StarHeadPairStatement` constructs the induction operators used for the paired summand in AGIKMS §7.5, pp. 131–132, from representation data for the geometric lemma of Appendix C, Theorem C.4.4(1), pp. 175–176. It is a derived sufficient condition for the operator hypotheses in `StarPairPacketStatement`.

Fix a table over a p-adic field, with the tower conditions, attached segment models and actual Jacquet operators. Take a line $\rho$ of positive rank $m$ and $d\ge 2$. Supply GL representations $S,X,Y$ of degrees $md,m(d-1),m(d-1)$ respectively and, if $d>2$, an interior factor $J$ of degree $m(d-2)$. The four rows have the following lengths, endpoint indices and residual tests in order.

|Factor|Length|Indices|First residual|Second residual|
|---|---|---|---|---|
|$S$|$d$|$d,d$|induce by $X$|induce by $Y$|
|$X$|$d-1$|$d-2,d$|unused|interior|
|$Y$|$d-1$|$d,d-2$|interior|unused|
|$J$ when present|$d-2$|$d-2,d-2$|unused|unused|

`TableJacquetData.HeadRows` asks for a strong segment head with cuspidal rank $m$. For every input label it requires admissible finite-length normalized induction and the geometric data of `FactorPositions` in `StarHeadSeries`. These include the two table parabolics, the topology and compact subgroup hypotheses, ordered double cosets, the two distinct end positions and the cut or exchange conditions for all remaining positions. At each end `TableLevi.HeadSide` uses the head action test and the residual intertwiner. In place of a specified constituent vector it tests the residual induction itself. The test `bySegment` requires equivalence with normalized induction at a listed Levi from the original label by the indicated factor. The interior uses this test for $J$ when present, and equivalence to the original input model when $d=2$. The `unused` test requires only admissibility and finite length.

The conclusion gives linear operators $A,U,Z,I$ on ambient multiplicity vectors, with the full constituent columns of induction by $S,X,Y,J$, taking $I$ to be the identity at $d=2$. It gives the unprojected `PairSeries` for these operators. Writing $D$ for the Jacquet operator at $(\rho,d)$, it gives the four `PairDerivative` identities
$$DA=AD+U+Z,\qquad DU=UD+I,\qquad DZ=ZD+I,\qquad DI=ID$$
and a nonzero column of $I$ at each irreducible label. The existence of the head and orbit data is a hypothesis.
