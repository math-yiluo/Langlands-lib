# Polynomial bounds for Hilbert representations

For a linear real reductive group $R$ in its given finite-dimensional real algebra, `RealReductiveGroup.algebraicScale` is
$$
s(g)=\max(1,\|g\|,\|g^{-1}\|).
$$
The norms use `moduleNormedRing` on the ambient algebra. This is `coverAlgebraicScale` for the identity cover and is continuous. `HilbertRepresentation.exists_norm_action_algebraicScale_le` gives constants $D\ge 0$ and $m\in\mathbb N$ such that $\|\pi(g)\|\le D s(g)^m$ for every $g$, for any jointly continuous Hilbert representation. This is the operator estimate used to study the smooth category in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.3, printed pp. 17–18 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The bound is derived here from the Cartan decomposition and uniform boundedness.

Write $g=k\exp X$ with $k$ in the maximal compact subgroup and $X$ in the noncompact Cartan summand. The dagger-fixed estimate `exists_exp_div_norm_le_of_dagger_eq` bounds $\exp(\|X\|/B)$ by a constant times $s(\exp X)$ for some $B>0$. By submultiplicativity and boundedness of $s(k^{-1})$, this gives $\exp(\|X\|/B)\le C s(g)$ uniformly.

By Banach–Steinhaus the action is uniformly bounded on compact sets. Use a bound $M\ge1$ on the exponential image of the closed Lie algebra ball of radius $B$. Put $n=\lfloor\|X\|/B\rfloor+1$. The exponential of $X$ equals the $n$th power of the exponential of $X/n$, so its action has norm at most $M^n\le M\exp(\|X\|/B)^m$ for any natural $m\ge\log M$. Multiplying by the uniform bound on the maximal compact subgroup proves the result. No connectedness or unitarity assumption is needed.
