# Local decompositions for the two lower transfer factors

`LateCutGridStatement` is an internal finite expansion for the restricted
comparison in Arthur, *The Endoscopic Classification of Representations*,
Lemma 7.3.2 and (7.4.7)–(7.4.16), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§§8.3–8.4, especially (8.4.1)–(8.4.10). It relates the local matching
problem of `LateOrbitalTransfer` to the ordered partitions of
`LateBlockOrbits` and the shifted distributions of `LateSquareProducts`.

Fix an ordered cut $c$ and a test at each variable place, including the
distinguished place. Replicate the bits of $c$ on the local constituents
*before* passing to the central quotient. At each place `CutList` writes
the given test as a finite sum of tests with pure matches. `CutGrid`
collects these lists. The first assertion gives existence from
`OrbitalMatches` at the variable places.

An index $j$ chooses one summand at every place. Write $P_j$ and $N_j$
for the products over those places of the two respective endoscopic
point distributions at zero on the chosen matches. Assuming `PointECR2`
at the variable places, every such grid satisfies

$$
\sum_j P_jN_j = Y(\bar c),
$$

where $Y$ is `variableProduct` on the original tests. Its shift is
already included in each local distribution. This equality needs no
principal twisted character identity.

For linear functionals $L$ and $R$ on two test spaces, `GridTensor`
requires a tensor $T=\sum_j p_j\otimes q_j$ paired with a scalar $bd$,
where $L(p_j)=bP_j$ and $R(q_j)=dN_j$. Both outside factors are fixed
across that grid. On the joint span `gridSpan` of these pairs, the
multiplication of $L\otimes R$ evaluated on $T$ equals the paired
scalar times $Y(\bar c)$. This assertion leaves membership of the
actual transferred adelic test and its outside coefficient to be shown.
