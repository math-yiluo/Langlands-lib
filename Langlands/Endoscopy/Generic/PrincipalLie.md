# The two Lie algebra comparisons in principal descent

`Langlands.Endoscopy.Generic.PrincipalLieStatement` supplies the Lie algebra identities in [principal descent](PrincipalDescent.md). This is a sufficient criterion motivated by the standard and nonstandard transfer of regular terms in Varma, *On descent and the generic packet conjecture*, Remark 6.10, Propositions 6.11 and 6.13(c) and the proof of Theorem 6.15, pp. 146–149. It uses the [coset tests](../Tempered/CosetTransferStatement.md) and [regular-ray limits](../Tempered/RegularRayStatement.md) for the two ends of the comparison.

Consider test spaces on $X,Z,Y$. The outside spaces are finite-dimensional over a nonarchimedean local field $F$, with the continuous actions and commuting scalar actions required for the regular-ray limits. The middle space is an additive topological group with a compact open exhaustion. Use the given additive Haar measures and self-dual bicharacters for the three Fourier transforms $T,T',T''$. Weighted quotient orbital rows $A_r,B_r$ on $X,Z$ define standard matching $A_r(x)=B_r(z)$ for all $r$. A second system $B'_s,C_s$ on $Z,Y$ defines nonstandard matching $B'_s(z)=C_s(y)$ for all $s$. The two systems may have different indices.

Assume the following conditions.

* Both pairs satisfy `CosetVolumes` and `CosetIntegrals`, with Fourier factors $\gamma$ and $1$, respectively.
* The endpoint germs $D,D'$ satisfy `InvariantFiber` for the indicated invariant maps, including square homogeneity. Take $t\in F^\times$ with $t^{2n}\to0$ and Haar modulus of norm less than one. At the distinguished rows $r_0,s_0$, assume `RegularSlices` with weights $\Delta$ and $1$ respectively.
* Let $A_n^*,C_n^*$ be the square dilations `ray` of these two rows with their respective regular dimensions. For every sufficiently large $n$ there are indices $r,s$ and complex scalars $a,c$ with

$$
 A_n^*=a A_r,\qquad a B_r=c B'_s,\qquad C_n^*=c C_s.
$$

Then both relations provide matches for all source tests. A standard match remains a match after applying $(\gamma T,T')$ and a nonstandard match after applying $(T',T'')$. There is a unique distribution $\Lambda$ on $Z$ satisfying

$$
 \Lambda(z)=\sum_j D'_j(y),\qquad
 \Lambda(z)=\sum_i\Delta_i D_i(x),\qquad
 \sum_j D'_j(T'' y)=\Lambda(T'z),
$$

where $D_i,D'_j$ are the regular distributions. The first and third identities hold on nonstandard pairs, the second on standard pairs. For `PrincipalDescentStatement` one may use the singleton family with sole entry $\Lambda$. The construction gives no geometric identification of $\Lambda$ on $Z$. The group transfer equations, the norms of $\gamma$ and $\Delta$, and verification of the coset and orbit hypotheses in any concrete case remain separate.
