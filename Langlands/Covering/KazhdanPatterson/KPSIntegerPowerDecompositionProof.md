# Proof of the S-integer factorization for the rank-two inducing torus

The theorem `kpSIntegerPowerDecomposition` proves `KPSIntegerPowerDecompositionStatement` at every universe level. Let \(K\) be a number field, \(S\) a finite set of finite places, \(n>0\), and suppose that the ring \(\mathcal O_S\) of \(S\)-integers, Mathlib's `Set.integer` for the coerced set \(S\), is a principal ideal ring. For \(a\in K^\times\) the theorem proves
\[
\bigl(\forall v\notin S,\ n\mid \operatorname{ord}_v(a)\bigr)
\iff
\exists\, b\in K^\times,\ e\in U_S,\ a=b^n e ,
\]
where \(\operatorname{ord}_v(a)\) is the coefficient `HeckeDivisor.principalDivisor a v` and \(U_S\) is `SUnitIndex.sUnits K S`. The theorem is the arithmetic input to the description of the rational points of the inducing torus in the rank-two example of Kazhdan and Patterson. Its order condition is the one the torus imposes at the finite places outside \(S\) on p. 128, and its units are all \(S\)-units; the section "Relation to the source" compares it with the display on p. 129. [Kazhdan–Patterson, *Metaplectic forms*, §II.3, pp. 128–129](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

The auxiliary results live in the namespace `Langlands.KazhdanPatterson.SIntegerPowerDecomposition`.

## Orders and valuations

1. `valuation_eq_exp_neg_principalDivisor` proves \(v(a)=\exp(-\operatorname{ord}_v(a))\) for the `v`-adic valuation `v.valuation K`, with values in `WithZero (Multiplicative ℤ)`. The coefficient of the principal divisor is defined through the idele divisor of the principal idele. The proof combines `valued_units` for the coordinate at \(v\), `ideleCoordinate_unitEmbedding`, and Mathlib's `valuedAdicCompletion_eq_valuation'`.
2. Consequently \(v(a)\le 1\), \(v(a)<1\) and \(v(a)=1\) are equivalent to \(\operatorname{ord}_v(a)\ge 0\), \(>0\) and \(=0\) (`valuation_le_one_iff_principalDivisor_nonneg`, `valuation_lt_one_iff_principalDivisor_pos`, `valuation_eq_one_iff_principalDivisor_eq_zero`).
3. `principalDivisorHom` packages `principalDivisor_mul` as a monoid homomorphism to multiplicatively written divisors. It gives the formulas for powers, inverses and finite products (`principalDivisor_zpow`, `principalDivisor_pow`, `Langlands.Global.HeckeDivisor.principalDivisor_inv`, `principalDivisor_prod`).
4. `mem_sUnits_iff`: since `Set.unit` is defined by \(v(a)=1\) for \(v\notin S\), the \(S\)-units are the elements of order zero at every finite place outside \(S\).
5. `principalDivisor_nonneg_of_mem`: a nonzero \(S\)-integer has nonnegative order outside \(S\). `principalDivisor_le_of_eq_mul`: if \(x=cg\) with \(c\in\mathcal O_S\) and \(x,g\neq0\), then \(\operatorname{ord}_w(g)\le\operatorname{ord}_w(x)\) for \(w\notin S\).

## An element of order one at each place outside S

Fix \(v\notin S\). `placeIdeal` is the ideal \(P_v=\{x\in\mathcal O_S : v(x)<1\}\) of \(\mathcal O_S\). It is closed under addition by the ultrametric inequality and under multiplication by \(\mathcal O_S\) because \(v\le 1\) on \(\mathcal O_S\).

`exists_principalDivisor_eq_single` proves that, when \(\mathcal O_S\) is a principal ideal ring, there is \(\pi\in K^\times\) with \(\operatorname{ord}_v(\pi)=1\) and \(\operatorname{ord}_w(\pi)=0\) for every finite \(w\notin S\), \(w\neq v\). Take for \(\pi\) the generator \(g\) of \(P_v\) (`Submodule.IsPrincipal.generator`). Every element of \(P_v\) is \(cg\) with \(c\in\mathcal O_S\).

- Mathlib's `intValuation_exists_uniformizer` gives \(r\in\mathcal O_K\) with \(v(r)=\exp(-1)\). Then \(r\in P_v\), so \(r=cg\). Hence \(g\ne0\) and \(\operatorname{ord}_v(g)\le\operatorname{ord}_v(r)=1\). Since \(g\in P_v\), also \(\operatorname{ord}_v(g)>0\), so \(\operatorname{ord}_v(g)=1\).
- For \(w\notin S\), \(w\ne v\), the maximal ideal of \(v\) is not contained in that of \(w\), so there is \(s\in\mathcal O_K\) in the prime of \(v\) and outside the prime of \(w\). Then \(s\in P_v\) and \(w(s)=1\). From \(s=c'g\) one gets \(0\le\operatorname{ord}_w(g)\le\operatorname{ord}_w(s)=0\); the lower bound holds because \(g\in\mathcal O_S\).

## The factorization

**Forward direction.** Let \(n\mid\operatorname{ord}_v(a)\) for all \(v\notin S\). Choose the elements \(\pi_v\) above for \(v\notin S\) and put \(\rho_v=\pi_v\) for \(v\notin S\) and \(\rho_v=1\) for \(v\in S\). For \(w\notin S\), \(\operatorname{ord}_w(\rho_v)\) is \(1\) if \(v=w\) and \(0\) otherwise. Let
\[
b=\prod_{v\in\operatorname{supp}(\operatorname{div} a)}\rho_v^{\operatorname{ord}_v(a)/n}.
\]
By the product and power formulas, \(\operatorname{ord}_w(b)=\operatorname{ord}_w(a)/n\) for \(w\notin S\); if \(w\) lies outside the support, both sides are \(0\). Put \(e=a\,(b^n)^{-1}\). For \(w\notin S\), \(\operatorname{ord}_w(e)=\operatorname{ord}_w(a)-n\cdot(\operatorname{ord}_w(a)/n)=0\) because \(n\) divides \(\operatorname{ord}_w(a)\). So \(e\in U_S\) by `mem_sUnits_iff`, and \(a=b^ne\).

**Reverse direction.** If \(a=b^ne\) with \(e\in U_S\), then for \(v\notin S\), \(\operatorname{ord}_v(a)=n\operatorname{ord}_v(b)+\operatorname{ord}_v(e)=n\operatorname{ord}_v(b)\).

The Lean proof uses only that the ideals \(P_v\) of \(\mathcal O_S\) are principal. It needs no extension of fractional ideals from \(\mathcal O_K\) to \(\mathcal O_S\).

## Relation to the source

On p. 128, with \(S=S(\mathfrak A)\) and assumption (A) that the ring of \(S\)-integers is a principal ideal domain, the local group \(H_{*,v}\) of the inducing torus consists of the diagonal matrices \(\operatorname{diag}(a_1,a_2)\) with
- \(\operatorname{ord}_v(a_1)\equiv\operatorname{ord}_v(a_2)\equiv 0\pmod n\) at finite \(v\notin S\), and
- \(a_1\in k_v^{\times n}\), \(a_2\in k_v^\times\) at \(v\in S\).

The display on p. 129 asserts, citing (A) and giving no argument, that \(\{x\in k^\times:\operatorname{ord}_v(x)\equiv 0\pmod n\ (v\in S(\mathfrak A))\}\) equals \(k^{\times n}U_n(\mathfrak A)\). Here \(U_n(\mathfrak A)\) is the group of \(S\)-units that lie in \(k_v^{\times n}\) for every \(v\in S(\mathfrak A)\). As printed, the order condition is indexed by \(v\in S(\mathfrak A)\).

`KPSIntegerPowerDecompositionStatement` is not that display. Its order condition is at the finite places outside \(S\), as in the torus on p. 128, and its units are all \(S\)-units. With this order condition the units cannot in general be restricted to \(U_n(\mathfrak A)\). For example, take \(K=\mathbb Q(i)\), \(n=2\) and \(S\) the prime \((1+i)\). The element \(1+i\) has order zero outside \(S\). Its order at \((1+i)\) is one, while \(b^2e\) with \(e\) a square in the completion at \((1+i)\) has even order there.

The theorem gives the arithmetic input to the calculation on p. 129. Let \(a_1,a_2\in k^\times\) be such that \(\operatorname{diag}(a_1,a_2)\) lies in \(H_{*,v}\) for every finite place \(v\). Both coordinates satisfy the hypothesis of the theorem, so \(a_j=b_j^n e_j\) with \(e_j\) an \(S\)-unit. For the first coordinate, \(e_1=a_1(b_1^n)^{-1}\) is an \(n\)-th power in \(k_v^\times\) for every \(v\in S\) because \(a_1\) is, so \(e_1\in U_n(\mathfrak A)\). This last step about local powers is not part of the Lean theorem.
