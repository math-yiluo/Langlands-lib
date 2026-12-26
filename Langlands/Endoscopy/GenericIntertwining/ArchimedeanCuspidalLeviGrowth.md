# Growth of the Levi component along the opposite radical

For a parabolic pair $P$ of a real reductive group, write $\mathfrak l$ for the Levi algebra `P.leviLie`, $\mathfrak n$ for the nilradical, $\bar N$ for the opposite radical `P.coverNbar (MonoidHom.id G)` and $H(n)$ for the split coordinate `P.inductionSplitCoord n` of the Iwasawa decomposition. The main result `exists_norm_ad_zeroLeviPart_le` states: for every $X\in\mathfrak l$ there is $C>0$ such that for all $n\in\bar N$

$$
\|\operatorname{Ad}(m_0(n))X\|\le C\bigl(1+e^{2\rho_P(H(n))}\bigr),
$$

where $m_0(n)$ is the zero Levi component `P.zeroLeviPart (P.inducingLevi (P.inducingPart n))` of the inducing part of $n$. The constant depends on $X$. The module `ArchimedeanCuspidalConvergence` uses this bound to control the Levi factor in the convergence part of Wallach, *Real Reductive Groups II* (1992), Theorem 15.4.1 (§15.4.2). A crude exponential bound of this kind suffices there because convergence is only claimed on a translated positive cone.

## Linear algebra of the Levi algebra

- `Submodule.exists_norm_le_mul_norm_add_of_disjoint`: if $A$ and $B$ are disjoint subspaces of a finite-dimensional real normed space, there is $C>0$ with $\|a\|\le C\|a+b\|$ for $a\in A$, $b\in B$. The proof writes the projection $a+b\mapsto a$ on the range of $A\times B\to E$ as a continuous linear map.
- `ad_sub_mem_nilradical_of_mem_leviLie`: for $X\in\mathfrak l$ and $n$ in the nilradical subgroup, $\operatorname{Ad}(n)X-X\in\mathfrak n$. The nilradical is the intersection of the Lie algebra with the contraction space of the regular unit $q$ (`nilradical_eq_lieAlgebra_inf_contractionSpace`). Since $q$ commutes with $X$, conjugating $\operatorname{Ad}(n)X-X$ by $q^{-m}$ gives $\operatorname{Ad}(q^{-m}nq^{m})X-X$. This tends to $0$ because $n$ lies in the contraction subgroup of $q$.
- `traceFormPairing_eq_zero_of_mem_leviLie`: the trace form pairs $\mathfrak l$ with $\mathfrak n$ trivially. The pairing is invariant under conjugation by $q^{-m}$. That conjugation fixes $X$ and contracts $Y\in\mathfrak n$ to $0$.
- `disjoint_leviLie_nilradical`: $\mathfrak l\cap\mathfrak n=0$, from the involution trace form (`involutionTraceForm_nilradical_leviLie`).
- `ad_mem_leviLie_of_mem_leviSubgroup`: the Levi subgroup preserves $\mathfrak l$.
- `ad_zeroLeviPart_eq`: on $\mathfrak l$ the zero Levi component of a Levi element $z$ acts as $z$. The split exponential factor commutes with $\mathfrak l$.
- `exists_norm_ad_inv_compact_le`: the operators $\operatorname{Ad}(k^{-1})$, $k\in K$, are uniformly bounded, by compactness of the maximal compact subgroup.

## The displacement by the opposite radical

For $X\in\mathfrak l$ and $n\in\bar N$, `leviDisplacement` is $\operatorname{Ad}(n)X-X$, an element of the opposite nilradical $V$. The second bullet above, applied to the opposite pair, puts it there. `exists_norm_leviDisplacement_le` bounds its norm by $Ce^{2\rho_P(H(n))}$. The proof reuses the compression from `OppositeRadicalGrowth`. Write $n=ks$ with $k\in K$ and $s$ in the inducing subgroup. The compression `oppositeAdCompression P k` of $\operatorname{Ad}(k^{-1})$ to $V$ sends the displacement to a vector that depends only on $k$. The reason is that the trace projection of $\operatorname{Ad}(s)X$ to $V$ vanishes (`oppositeTrace_inducing_ad`), and so does that of $X$ (`traceFormPairing_eq_zero_of_mem_leviLie`). Cramer's rule in a basis of $V$ writes $\det(T_k)$ times the displacement as a continuous function of $k$. That function is bounded on $K$. `oppositeAdCompression_det` gives $|\det T_k|=e^{-2\rho_P(H(n))}$, which yields the bound.

## Proof of the main estimate

Write $n=ks$ as above and $s=zm$ with $z$ in the Levi subgroup and $m$ in the nilradical subgroup. Then $\operatorname{Ad}(m_0(n))X=\operatorname{Ad}(z)X$ by `ad_zeroLeviPart_eq` and `inducingLevi_eq`, and

$$
\operatorname{Ad}(s)X=\operatorname{Ad}(z)X+\operatorname{Ad}(z)\bigl(\operatorname{Ad}(m)X-X\bigr),
$$

with the first term in $\mathfrak l$ and the second in $\mathfrak n$. Disjointness bounds $\|\operatorname{Ad}(z)X\|$ by a constant times $\|\operatorname{Ad}(s)X\|$. Finally $\operatorname{Ad}(s)X=\operatorname{Ad}(k^{-1})(X+\operatorname{Ad}(n)X-X)$, and the uniform bound on $\operatorname{Ad}(k^{-1})$ together with `exists_norm_leviDisplacement_le` gives $\|\operatorname{Ad}(s)X\|\le M(\|X\|+C_1e^{2\rho_P(H(n))})$.
