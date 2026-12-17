# The commuting square and the regular opens

`Langlands.Ngo.Nonstandard.toralSchemeComparison` proves
[`ToralSchemeComparisonStatement`](ToralSchemes.md) from the two
[comparisons of coordinate rings](ToralComparison.md). The square is the
split affine part of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 1.12.6, pp. 24–25 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The construction stops before the twist by the common torsor. The assertion
about the regular opens follows from the comparison of root products.

## The quotient maps

Write $P_A$ for the symmetric algebra on $R\otimes_{\mathbb Z} X_A$,
$C_A$ for its Weyl invariants and $i_A:C_A\to P_A$ for the inclusion.
Use the same notation for $B$. When both lattice indices are units in $R$,
[`toralComparison`](ToralComparisonProof.md) gives an isomorphism $t:P_B\to P_A$ identifying
the linear forms on matching integral characters. Applying the second part
of the comparison to this $t$ gives $c:C_B\to C_A$ satisfying
`RestrictsToInvariants A B t c`. Evaluating on each $f\in C_B$ gives the
identity of $R$-algebra maps
$$
 t\circ i_B=i_A\circ c.
$$
The proof takes opposite morphisms and applies `algSpec`. Its composition
law yields
$$
 \pi_B\circ\tau=\nu\circ\pi_A
$$
as morphisms over $\operatorname{Spec} R$, where $\tau$ and $\nu$ are
induced by $t$ and $c$ and the quotient maps $\pi_A,\pi_B$ by the inclusions.

## Pullback of the regular open

Assume in addition that $2$ is a unit in $R$. For these same $t,c$,
[`toralDiscriminant`](ToralDiscriminantProof.md) gives $c(\Delta_B)=s\cdot\Delta_A$ for a
unit $s\in R^\times$, with $\Delta$ the product of all root differentials.
By definition of the map on spectra, $\nu^{-1}D(\Delta_B)=D(c(\Delta_B))$.
The image of $s$ in $C_A$ is a unit, so `Ideal.unit_mul_mem_iff_mem`
shows that $c(\Delta_B)$ belongs to a prime ideal of $C_A$ exactly when
$\Delta_A$ does. Taking complements gives $\nu^{-1}D(\Delta_B)=D(\Delta_A)$.
