# Finite Galois models of the twisted Levi reductions

Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §2, p. 1235, uses the absolute Galois group
of a separable closure $K=F^s$ together with a commuting sign. The two
sets in §6.1, pp. 1277–1280, Lemmas 6.1.1 and 6.1.6 and Fact 6.1.7,
carry this action. `LeviSplittingComparisonStatement` states the derived
comparison with finite Galois models. The algebraic assertion makes sense
over an arbitrary field. This module states it without proof.

Fix a twisted Levi inclusion $M\to G$, a maximal torus $S\to M$, the
largest central subtorus $Z\to M$ with factorization $t:Z\to S$, and a
torus quotient $q:M\to A$ by the derived subgroup. A `LeviCoverDiagram`
records the signed partition of the roots of $G$ at $S$ into the roots
of $M$ and their complement, and the two signed surjections

$$
R(S,G)\setminus R(S,M) \xrightarrow{\pi} R_S \xrightarrow{r} R(Z,G).
$$

Here $R_S$ is the model at $S$ used in Definition 6.1.2. The first map
sends a root to its whole Weyl orbit. The composite restricts a root to
$Z$. The labels of both targets lie on $A$, and the diagram requires the
fibre sums for both arrows and their composite. In particular the label
of a weight $\beta$ pulls back to $n_\beta\beta$ on $Z$.

The proposition asserts existence over $K$ and existence of a finite
Galois subextension $E/F$ splitting $S$. Every such $E$ splits $Z$ and
$A$, admits a diagram, and gives a comparison of **any** two diagrams
at $E$ and $K$ with these fixed maps. `CoverDatum.IsScalarExtension`
requires the action at $K$ to come from restriction to $E$, the signs to
agree, and the labels to correspond by `characterExtension`.
`LeviCoverDiagram.IsScalarExtension` requires such bijections for all five
sets. They commute with the partition and each arrow. The underlying
weights on $Z$ extend as characters and the multiplicities agree. Thus
orbits with identical labels remain separate, as required by Remark 6.1.3.
The comparison uses the component at $S$ of the geometric system. It does
not require $E$ to split every maximal torus of $M$.

To see the origin of the comparison, take a finite Galois splitting
field of $S$ as in `commonSplittingField`. The central subtorus and the
abelian quotient split with $S$. Extension of scalars identifies the
two split root data for each group, as in `finiteSplittingDescent`.
It therefore identifies their root sets and intertwines the reflections
of $M$. In the split case the normalizer image is the Weyl action of
that root datum, giving the orbit comparison. Restriction along $t$
commutes with scalar extension, so the fibres over each weight have the
same size by Lemma 6.1.6(1). The two sums in Fact 6.1.7 then compare the
labels by injectivity of pullback from $A$ to $S$. Surjectivity of the
projections transmits the signed equivariance of roots to both targets.
