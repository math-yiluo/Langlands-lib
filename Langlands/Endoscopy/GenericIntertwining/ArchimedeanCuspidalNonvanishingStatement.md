# Nonvanishing of the continued Jacquet functionals

`CuspidalJacquetNonvanishing` states that the continued Jacquet functional is nonzero at every exponent. This is the nonvanishing part of `CuspidalJacquetExistence`. It is a derived formulation of injectivity in Wallach, *Real Reductive Groups II*. Wallach proves injectivity in the convergence chamber in §15.4.2, p. 382, and at every exponent in the proof of Theorem 15.6.7, pp. 399–400. This module states the result and does not prove it.

## Statement

The data and hypotheses are those of `CuspidalJacquetExistence` in `ArchimedeanCuspidalStatement`: `GenericCell B P c χ`, a cuspidal pair $P$, a unitary irreducible discrete series $\sigma$ of the zero Levi, and `SmoothWhittaker c χ σ ω`. In addition, $\Omega$ is a family of Whittaker functionals, $\Omega(x)\in\mathrm{Wh}_\chi(\operatorname{Ind}_P\sigma_x)$ for every complex exponent $x$, satisfying `EntireJacquet c χ σ ω Ω` of `ArchimedeanEntire`. The conclusion is $\Omega(x)\neq0$ for every $x$.

By `EntireJacquet.unique` there is at most one such family. So the statement concerns the continuation of the Jacquet integrals from the cone where they converge.

## Relation to the source

Wallach's Theorem 15.4.1 asserts that $J_{P,\sigma,\nu}$ is a linear bijection from $\mathrm{Wh}_\chi(H_\sigma^\infty)$ to $\mathrm{Wh}_\chi(I^\infty_{P,\sigma,\nu})$ for $\nu$ in the chamber, and §15.4.2 proves injectivity there. Theorem 15.6.7 asserts bijectivity of the continued map for all $\nu$ when $\sigma$ is irreducible and admissible. Applied to the single nonzero functional $\omega$, injectivity says exactly that $\Omega(x)\neq0$. The present statement asks only for this consequence.

Wallach's argument uses sections supported in the open Bruhat cell (§15.4.2, p. 382, with Corollary 2.2.11; the sections $F(\nu,v)$ on p. 400). Fix a smooth compactly supported function $\varphi$ on the integrated unipotent group whose integral against $\chi^{-1}$ is $1$, and a smooth vector $v$. The section equals $\varphi(n)\,v$ on the cell, transformed by the parabolic, and vanishes off the cell. Its Jacquet integral has a compactly supported integrand, so it converges at every exponent and equals $\lambda(v)$. In the right covariant conventions of the Library the cell is the set of elements $n^{-1}k\,p$ with $n$ in the integration subgroup of `c`, $k$ equal to `c.long` and $p$ in the parabolic subgroup of $P$.
