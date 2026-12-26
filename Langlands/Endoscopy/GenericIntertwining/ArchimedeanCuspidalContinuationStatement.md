# Holomorphic continuation of Jacquet integrals for discrete series data

`CuspidalJacquetContinuation` states the holomorphic continuation assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1, p. 381. The statement takes absolute convergence on a translated positive cone as a hypothesis. Wallach's §§15.5–15.6, pp. 383–404, prove the continuation. This module states the result and does not prove it.

## Data and hypotheses

The data and the first five hypotheses are those of `CuspidalJacquetExistence` in `ArchimedeanCuspidalStatement`:

- `GenericCell B P c χ`;
- the pair $P$ is cuspidal;
- $\sigma$ is unitary;
- $\sigma$ is an irreducible discrete series of the zero Levi;
- `SmoothWhittaker c χ σ ω`.

The last hypothesis is the conclusion of `CuspidalJacquetConvergence`: there is a real $t$ such that, for every exponent $x$ in `P.positiveConeTranslate t` and every smooth section $F$ at $x$, the function `integrand c χ ω F`, given by
$$
n\longmapsto \omega\bigl(F(n^{-1}k)\bigr)\,\chi(n)^{-1}\qquad (k=\texttt{c.long}),
$$
is integrable for `c.μ`.

## Conclusion

There is a family $\Omega$ of Whittaker functionals, $\Omega(x)\in\mathrm{Wh}_\chi(\operatorname{Ind}_P\sigma_x)$ for every complex exponent $x$, with `EntireJacquet c χ σ ω Ω`. That predicate of `ArchimedeanEntire` asks for two things.

- There is a real $s$ such that, for $x$ in `P.positiveConeTranslate s` and every smooth section $F$ at $x$, the integrand above is integrable and its integral is $\Omega(x)(F)$. The translate $s$ can be different from the $t$ of the hypothesis.
- Along every complex affine line of exponents $z\mapsto p(z)$ (direction zero allowed), every family of smooth sections that is flat, meaning that its restriction to the maximal compact subgroup does not depend on $z$, has an entire scalar function $z\mapsto\Omega(p(z))(f(z))$.

## Relation to the source

Wallach's theorem asserts that $\nu\mapsto J_{P,\sigma,\nu}(\lambda)$ extends from the chamber of convergence to a weakly holomorphic map on all of $(\mathfrak a_P^*)_{\mathbb C}$. Weak holomorphy is tested on the compact picture of the induced representations, which is the role of flat families here. The change from Wallach's conventions is explained in `ArchimedeanCuspidalStatement`. The convergence hypothesis is the first assertion of the same theorem, which Wallach proves first in §15.4.2 and uses as the starting point of the continuation. The statement separates the two assertions, so `CuspidalJacquetConvergence` and this statement together give the existence part of `CuspidalJacquetExistence`.

Wallach proves the continuation first for a minimal parabolic pair and a finite-dimensional representation of its zero Levi (§§15.6.2–15.6.4, pp. 394–398). This step uses the algebraic results of §15.5 (Theorem 15.5.7) and Theorem 15.6.1, p. 393, which bounds the dimension of the Whittaker functionals of a minimal principal series. For a general cuspidal pair, Theorem 15.6.7, pp. 399–400, writes $\sigma$ as a quotient of a principal series of the zero Levi and passes the continuation through the resulting exact sequence of induced representations.
