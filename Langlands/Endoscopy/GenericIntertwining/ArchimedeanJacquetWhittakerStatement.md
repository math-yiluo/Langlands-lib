# Whittaker equivariance of absolutely convergent Jacquet integrals

`JacquetIntegralWhittaker` states that an absolutely convergent Jacquet integral is a Whittaker functional, that is, it transforms under the Whittaker subgroup by the character. In Wallach, *Real Reductive Groups II*, §15.4.1, p. 381, this is part of Theorem 15.4.1: in the range of convergence the Jacquet integral $J_{P,\sigma,\nu}(\lambda)$ of formula (1) lies in $\mathrm{Wh}_\chi(I^\infty_{P,\sigma,\nu})$. This module states the result and does not prove it.

## Data and hypotheses

The data are a minimal parabolic pair `B`, a parabolic pair `P`, a Jacquet cell `c` with Whittaker subgroup `U`, a character `χ` of `U`, a Hilbert representation `σ` of the zero Levi subgroup of `P`, a linear form `ω` on its carrier and a complex exponent `x` of `P`. The hypotheses are:

- `GenericCell B P c χ`;
- `SmoothWhittaker c χ σ ω`;
- for every smooth section $F$ in `P.normalizedInductionSmooth σ x`, the function `integrand c χ ω F`,
$$
n\longmapsto \omega\bigl(F(n^{-1}k)\bigr)\,\chi(n)^{-1}\qquad (k=\texttt{c.long}),
$$
is integrable for the Haar measure `c.μ` on `c.domain`.

## Conclusion

For every $u\in U$ and every smooth section $F$ at $x$,
$$
\int \texttt{integrand c χ ω}\,(\operatorname{Ind}(u)F)\,d\mu=\chi(u)\int\texttt{integrand c χ ω}\,F\,d\mu ,
$$
where $\operatorname{Ind}(u)F$ is `Ind P σ x u F`, the left translate of $F$ by $u$.

## Relation to the source

Wallach states the Whittaker property without separate proof; it is a change of variables. In the conventions here, `GenericCell` gives $U=kN_Bk^{-1}$, and `c.domain` is $k\bar N_Pk^{-1}$, a normal subgroup of $U$. Write $u=u_M\,d$ with $d$ in `c.domain` and $u_M=kmk^{-1}$ for some $m$ in the nilradical of `B` that lies in the zero Levi subgroup of `P`. Then:

- right translation of $n$ by $d$ and conjugation by $u_M$ preserve the Haar measure on `c.domain`, the second because $u_M$ acts on it by a unipotent automorphism;
- the factor $m$ moves through $F$ by its right covariance and is absorbed by `ω` through the equivariance clause of `SmoothWhittaker`, which contributes $\chi(u_M)$;
- the character factors combine to $\chi(u)$.

The hypothesis asks for integrability of every smooth section at the single exponent $x$. By the first assertion of Theorem 15.4.1, this holds on Wallach's chamber of convergence when `P` is cuspidal and `σ` is an irreducible discrete series.
