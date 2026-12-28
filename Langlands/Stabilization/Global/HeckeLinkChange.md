# Ordinary stabilization after changing auxiliary groups

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–137, discusses the effect of auxiliary data on transfer and the extension by zero from a component before the sum (3.2.3). `HeckeLinkChangeStatement` derives a conditional form of that sum in which the auxiliary group can be refined separately for each proper elliptic class. It also gives a finite formula requiring choices only on a set determined by the source test.

## The transfer and its value

Write $x$ for the projected test obtained by restricting the Hecke function $f$ to the ordinary height domain and extending by zero on the complementary components. Fix an ordinary diagram $A$, a site $i$, its Hecke data $D$ and a proper class $c$. Here “proper” excludes just the quasisplit self class. In particular the principal class of a nonquasisplit group is retained.

A `HeckeAuxiliaryRead.Refinement` starts with the transfer of the given link at $c$. It has a chart compatible at its finite levels in the sense of `HeckeLinkEvaluation`. The second setup is over the same realization, with source levels taken from the first. It has its own transfer, chart, and quasisplit site of a possibly different diagram. The map from the second auxiliary group to the first has a weighted pullback with a unitary adelic weight trivial on rational points. The hypotheses include the normalized local comparisons of factors and stable orbital integrals, with a single joint block at infinity, and agreement of ordinary orbital data.

`Matches x g` allows **any** tensor $g$ transferring a source representative of $x$ after the canonical change of source indices. Such a tensor exists. Indeed `exists_pair` gives an original pair, and `lifted` transports the matching by `AuxiliaryComparison.adelic`. The transported tensor reads as a weighted pullback. In coordinates its value at $y$ is the old test evaluated at the projection of $y$, multiplied by the weight at $y$. Thus even this particular choice of matching test changes wherever that weight differs from one and the old value is nonzero, as in `HeckeAuxiliaryRead.changed`.

The hypotheses `D.Inputs` and `Refinement.Valid t` include the ordinary trace, transfer, stability, lower nullity and zero shift hypotheses on the diagrams. `Valid` also requires `HeckeDiagram.Change` for the indicated twist at $t$. This compares ordinary spectral data, proper classes and coefficients, and orbital rows recursively on the descendants. For $t\geq 0$, `term_eq` identifies the resulting residual value on $g$ with $A$'s original transferred term. It chooses an original transfer of the witness for `Matches`, uses `HeckeAuxiliaryRead.term` there and then `HeckeAuxiliaryRead.residual` on the two transfers. Consequently two refinements give the same value even with different source representatives and unrelated target tensors. This comparison concerns refinements of a fixed link. Existence of such refinements and the underlying spectral and local comparisons are hypotheses.

## A single finite set for all radii

`bounded` obtains a finite set $s$ of proper classes from the diagram's unramified support condition and elliptic finiteness. Outside $s$ the original orbital transfer class of $x$ vanishes. Its chosen linear representative therefore vanishes. By `term_eq` the refined value there is zero for every nonnegative radius and every valid choice. Write $v_c$ for the refined value. The ordinary discrete comparison becomes

$$
 I_{\mathrm{disc},t}(f)=\sum_{c\in s}\iota(G,c)v_c +
 \begin{cases} D.\mathrm{residual}_i(t)(f)&G\text{ quasisplit},\\
 0&\text{otherwise}.\end{cases}
$$

`finite_eq` restricts `proper_hasSum` to $s$ and uses uniqueness of the sum. The quasisplit identity follows from the defining subtraction. For a nonquasisplit group the ordinary stabilization input is `HeckeDiagram.Comparison`, equality on cofinally many projected levels. With transfers for all proper classes, principal relevance in the quasisplit case and coefficient one on the self class, `refined_sum` gives the `HasSum` over the full elliptic index by substitution into `Diagram.endoscopic_hasSum`.
