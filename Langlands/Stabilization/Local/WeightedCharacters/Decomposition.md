# Independence of the decomposition of the weights

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, p. 1181, explain after (1) why the ordinary unramified character does
not depend on the chosen decomposition of the set of weights. They use the
splitting rule for families. `DecompositionStatement` gives the corresponding
independence directly for the Euclidean descent recursion. It also gives the
consequence for the endoscopic sum of p. 1182.

## Relative directions

For each Levi index $L$ let $U_L=\mathcal A_{\tilde M}^L$ be the orthogonal
complement of $\mathcal A_L$ within $\mathcal A_{\tilde M}$, implemented as
`UnramifiedSystem.relative`. The finite Levi index set is a join semilattice.
`FullPairs` requires

$$
 U_{P\vee Q}=U_P+U_Q,\qquad
 (P,Q)\in\mathrm{pairs}(L)\iff
 P\vee Q=L\quad\text{and}\quad U_P\cap U_Q=0.
$$

These hypotheses express the description of the contributing pairs by their
relative spaces. In the Levi interpretation, joining two Levi spaces amounts
to intersecting their split subspaces. The theorem uses the displayed
properties and does not classify the Levi spaces of a given group.

## Product and trees

For functions on the Levi index set put

$$
 (f*g)(L)=\sum_{(P,Q)\in\mathrm{pairs}(L)}
 d_{\tilde M}^L(P,Q) f(P) g(Q).
$$

The coefficient is `descentD`, the Euclidean volume factor for addition of
the relative directions. `ordinaryStep` is this product. The statement gives
commutativity and associativity. Two trees whose lists of leaves differ by a
permutation then have equal ordinary values for every assignment of functions
to the leaves. This includes all binary decompositions of the same nonempty
finite weight set, with each weight appearing once.

If `Compatible` holds as well and the single-weight identities hold on the
common parameter filter, the two endoscopic sums agree on this filter.
This last conclusion concerns the sums over translates. Independence of an
individual stable term requires further information.
