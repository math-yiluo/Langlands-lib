# Discrete series induction as a quotient of minimal principal series

`CuspidalQuotientStages` is derived from the construction in Wallach, *Real Reductive Groups II*, §§15.6.6–15.6.7, pp. 398–400. There Wallach realizes $I^\infty_{P,\sigma,\nu}$ as a quotient of a principal series $I^\infty_{P_0,\delta,\xi+\nu}$ induced from a minimal parabolic, by a quotient map that does not depend on $\nu$ in the compact picture. Here the quotient is also decomposed according to the components of the minimal flag space. This module states the result and does not prove it.

## Data and hypotheses

The ambient real reductive group $G$ carries its Borel $\sigma$-algebra (`BorelSpace G`). The data are a minimal parabolic pair `B`, a parabolic pair `P`, a Jacquet cell `c` with Whittaker subgroup `U`, a character `χ` of `U` and a Hilbert representation `σ` of the zero Levi subgroup of `P`. The following hypotheses also occur in `CuspidalJacquetExistence` in `ArchimedeanCuspidalStatement`.

- `GenericCell B P c χ`;
- the pair $P$ is cuspidal;
- $\sigma$ is unitary;
- $\sigma$ is an irreducible discrete series of the zero Levi.

## Conclusion

The conclusion supplies the following data.

- a minimal parabolic pair $P_0$, a natural number $r$ and a family of Jacquet cells $c_i$ indexed by `Fin r` for the same subgroup `U`, with `GenericCell B P₀ (c₀ i) χ` for each $i$,
- a unitary irreducible Hilbert representation $\delta$ of the zero Levi subgroup of $P_0$;
- an exponent $\xi$ of $P_0$ and a complex linear map $\iota$ from the exponents of $P$ to those of $P_0$;
- for each complex exponent $x$ of $P$, linear maps
$$
T_x,\ L_{i,x}:\ \texttt{P₀.normalizedInductionSmooth}\ \delta\ (\xi+\iota x)\longrightarrow \texttt{P.normalizedInductionSmooth}\ \sigma\ x .
$$

These satisfy the following conditions for all exponents $x,x'$ of $P$.

1. $T_x$ intertwines the left translations: $T_x(\operatorname{Ind}(g)F)=\operatorname{Ind}(g)(T_xF)$ for $g\in G$.
2. $T_x$ is surjective.
3. $T_x$ is continuous for the smooth topologies `P₀.smoothInductionTopology δ (ξ + ι x)` and `P.smoothInductionTopology σ x`.
4. *Compact locality.* If $F$ at $\xi+\iota x$ and $F'$ at $\xi+\iota x'$ agree on the maximal compact subgroup `R.maximalCompact`, then so do $T_xF$ and $T_{x'}F'$.
5. $T_x F=\sum_i L_{i,x}F$ for every section $F$.
6. Each $L_{i,x}$ intertwines left translation by $U$.
7. Each $L_{i,x}$ is continuous for the same smooth topologies.
8. For each $i$, if $F(n^{-1}k_i)=F'(n^{-1}k_i)$ for all $n$ in the domain of $c_i$, where $k_i$ is its long representative, then $(L_{i,x}F)(n^{-1}k)=(L_{i,x'}F')(n^{-1}k)$ for all $n$ in `c.domain`, where $k=\texttt{c.long}$.

## Relation to the source

In §15.6.7, p. 399, Wallach takes an irreducible finite-dimensional representation $\delta$ of ${}^0M_0$ and $\xi\in(\mathfrak a_0\cap{}^0\mathfrak m)^*_{\mathbb C}$ such that there is a surjective $({}^0\mathfrak m,K\cap M)$-homomorphism $S$ of the principal series $I_{Q,\delta,\xi}$ of ${}^0M$, with $Q=P_0\cap{}^0M$, onto the Harish-Chandra module of $\sigma$. Such data exist by Casselman's subrepresentation theorem applied to the contragredient of $\sigma$. By Wallach's Theorem 11.6.7, $S$ extends to a continuous ${}^0M$-intertwining operator from $I^\infty_{Q,\delta,\xi}$ onto $H_\sigma^\infty$. Applying smooth induction from $P$ gives the surjection $S_2$, $S_2(f)(k)=S(f(k))$, of the exact sequence displayed on p. 399. By §15.6.6, pp. 398–399, induction in stages identifies $I_{P,I_{Q,\delta,\xi},\nu}$ topologically with $I_{P_0,\delta,\xi+\nu}$ as a representation of $G$ (the isomorphism of §10.1.13). Here $\xi+\nu$ uses the decomposition $\mathfrak a_0=(\mathfrak a_0\cap{}^0\mathfrak m)\oplus\mathfrak a_P$, which is the map $\iota$. The map $T_x$ is $S_2$ composed with this isomorphism. Clauses 1–3 restate the properties of $S_2$.

Clause 4 is Wallach's remark, p. 399, that the total spaces and the maps $S_1,S_2$ do not depend on $\nu$: in the compact picture, $T_x$ is one map independent of $x$.

## Finite extensions in the quotient construction

Use right covariance as in `ArchimedeanCuspidalStatement`. Choose $P_0$ opposite to $B$ inside $P$. Put $M={}^0M_P$, $C={}^0M_{P_0}$ and $A_L=A_0\cap M$. Then $C$ is compact and $Q=P_0\cap M=C A_L (N_{P_0}\cap M)$. The construction of the Levi quotient also works when $M$ has components acting by outer automorphisms. Here is the reduction to the connected subrepresentation theorem.

Take an irreducible summand of the restriction of the contragredient to $M^\circ$. Restriction is a finite direct sum by finite index and unitarity. Project to that summand and use the connected subrepresentation theorem for $Q\cap M^\circ$. Evaluation at the identity of this embedding gives a nonzero covariant map on smooth vectors with values in an irreducible representation $\tau$ of $C\cap M^\circ$, with a fixed split character and trivial radical action. Its translates by $C$ give a $Q$-covariant map with compact part $\operatorname{Ind}_{C\cap M^\circ}^C\tau$. Indeed $C$ fixes $A_L$ pointwise and normalizes $N_{P_0}\cap M$, so the split character and trivial radical action are common to all translates. Project to an irreducible compact summand on which this map is nonzero. Translating the resulting map by $M$ gives the principal series embedding by irreducibility. Dualizing gives the quotient data $\delta,\xi$ in the conventions of the statement, with $\delta$ unitary by compactness.

In this argument one may globalize the connected embedding first. Smooth vectors for a finite extension are the smooth vectors for the identity component. Closed image and the induced topology for the resulting embedding follow already from the connected globalization theorem after restriction, since the principal series restricts to a finite sum of connected principal series on the clopen parts of $M/Q$. The same restriction argument gives surjectivity of the dual map on smooth globalizations. Smooth induction in stages and the compact-picture quotient use the same pointwise formulas on all components. In the compact picture, exactness follows by applying smooth functions on the compact group to the Fréchet quotient and averaging over $K\cap M$ for covariance.

## Components of the flag space

Write $H=G^\circ$. Partition $G$ into the finitely many clopen cosets $D_i=k z_i H C$. These are the preimages of the connected components of $G/P_0$ since $A_0 N_{P_0}\subset H$. Take $z_i\in K$ normalizing the split part of $B$ and preserving its positive system. Such a representative exists in every component of $G$. Start with a compact representative by Cartan decomposition, then adjust it in $K\cap H$ by conjugacy of maximal split parts and the transitive action of the connected group's Weyl group on chambers. Set $k_i=kz_i$. The domain $k_i N_B k_i^{-1}=U$ admits a Haar measure for its induced Borel structure. The $z_i$ permute the simple restricted root spaces, so the same $\chi$ gives `GenericCell` for each of these choices.

Multiply $F$ by the indicator of $D_i$ to get $\pi_i F$. The set is right $P_0$-stable and left $U$-stable since $U\subset H$ and $H$ is normal. The cut is smooth and continuous in the smooth topology because the indicator is locally constant, so it multiplies every compact derivative by the same indicator. Thus $L_{i,x}=T_x\pi_i$ gives clauses 5–7. Left translation by a general element of $G$ can permute the pieces.

## Comparison at two exponents

Take $g=n^{-1}k$ with $n$ in `c.domain`. The value $(L_{i,x}F)(g)$ is $S$ applied to $m\mapsto(\pi_i F)(gm)$ on $M$. In each component of $M$ choose a compact representative $z$ normalizing $A_L$ and preserving the positive system for $N_B\cap M$, by the same connected conjugacy argument inside $M$. It fixes $A_P$ and preserves $N_{\overline P}$, so it normalizes the full minimal split part and preserves $N_B$. Connected Bruhat density in $M^\circ$ gives a dense subset of this component of the form $m=vzq$, where $v\in N_B\cap M$ and $q\in Q\cap M^\circ$. On this subset
$$
gm=k\big((k^{-1}n^{-1}k)v\big)zq.
$$
If $kz\notin D_i$, both cuts vanish. Otherwise $z_i^{-1}z\in HC$ and this compact element normalizes the split part and preserves the positive system. Remove its $C$ factor. The remaining element belongs to $K\cap H$ and has Weyl action stabilizing the chamber, hence trivial. Thus $z_i^{-1}z\in C$. The parenthesized factor is in $N_B$, so $gm=n_0^{-1}k_i q'$ for some $n_0\in U$ and $q'\in Q$. In the covariance factor for $q'$ the exponent is evaluated only on $A_L$, where $\xi+\iota x$ restricts to $\xi$. Agreement on the $i$-th slice therefore gives agreement of the two cut Levi functions on a dense subset of **each** component. Continuity and application of $S$ give clause 8. This argument allows even the case that no point of $gM$ belongs to $D_i$.
