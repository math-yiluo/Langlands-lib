# Detecting integral cocharacter coordinates by geometric points

Let $T$ be a commutative group scheme over a field $F$. For an extension $K/F$, a cocharacter $\nu$ of $T_K$, and a unit $x\in K^\times$, `ScalarPoints.atUnit` is $\nu(x)$ viewed as an element of $T(K)$. It uses the affine base change equivalence. Postcomposition by an isomorphism of geometric groups acts on this point by that isomorphism (`atUnit_congr`).

## Detection of the pairing

Suppose two cocharacters have equal values on all units from an infinite subfield $R$ of $K$. For any character $\chi$ of $T_K$, evaluating $\chi$ gives the two integer powers of the unit with exponents $\langle\chi,\nu\rangle$ and $\langle\chi,\nu'\rangle$. Injectivity on units descends equality to $R$. The only integer power identically one on the units of an infinite field is the zeroth power, so the pairings agree. This proves `pairing_of_atUnit` without reducing the exponents modulo the characteristic.

## Two ways to transport values

Let $E/F$ be an extension, $a:T_E\simeq U$ an isomorphism, and $P$ a field over $E$. Write $a_P:T_P\simeq U_P$ for `ScalarTorusCup.factor`. The point $\nu(x)$ of $T(P)$ maps to $(a_P\circ\nu)(x)$ in $U(P)$. To prove this, `atUnit_tensor` identifies evaluation with tensor evaluation on the pure tensor of $x$ and $\nu$ by comparing the two identity tests of the multiplicative group. Then `factor_evaluation` gives the result. Also, extending both the cocharacter and unit to a larger field extends their value, by the tower formula and naturality of cocharacter evaluation.

Now let $K/F$ and $L/E$ be geometric coefficient fields with an $F$-isomorphism $j:K\simeq L$. The map on geometric points first applies $j$ and then uses $a$.

* If $K,L$ contain $P$ compatibly with $j$, `transport_atUnit` applies the preceding formulas over $P$ and extends the resulting identity to the geometric points for each $x\in P^\times$.
* If $L$ is viewed as a $K$-algebra by $j$, `transport_geometric` first extends a cocharacter of $T_K$ to $L$, then applies $a_L$. Its value at $j(x)$ is the image of the original value at $x$ for every $x\in K^\times$.
