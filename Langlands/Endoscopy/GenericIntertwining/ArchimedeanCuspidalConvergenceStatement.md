# Absolute convergence of Jacquet integrals for discrete series data

`CuspidalJacquetConvergence` states the convergence assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1, p. 381. Wallach proves it in §15.4.2, pp. 381–382, by bounding the inducing functional on the values of a section and applying Theorem 4.5.4. The Library form is weaker than the source: it asks for convergence on some translate of the positive cone, not on the whole chamber. This module states the result and does not prove it.

## Data and hypotheses

The data and hypotheses are those of `CuspidalJacquetExistence` in `ArchimedeanCuspidalStatement`. There is a real reductive group $G$ with parabolic pairs $B$ and $P$, and a `JacquetCell` $c$ for a subgroup $U$ with a character $\chi$, satisfying `GenericCell B P c χ`. The pair $P$ is cuspidal. $\sigma$ is an irreducible unitary discrete series Hilbert representation of the zero Levi. $\omega$ is an algebraic linear functional on its space that satisfies `SmoothWhittaker c χ σ ω`, so it is continuous on smooth vectors, nonzero on some smooth vector and equivariant.

## Conclusion

There is a real $t$ with the following property. Let $x$ be an exponent in `P.positiveConeTranslate t` and let $F$ be a smooth section of the normalized induction at $x$. Then the scalar function
$$
n\longmapsto \omega\bigl(F(n^{-1}k)\bigr)\,\chi(n)^{-1}
$$
on the integration subgroup of $c$ is integrable for the Haar measure `c.μ`. Here $k$ is `c.long`, and the function is `integrand c χ ω F` of `ArchimedeanLine`.

## Relation to the source

`ArchimedeanCuspidalStatement` explains how Wallach's left covariant conventions become the right covariant conventions used here. The Haar measure and the character transport together. Wallach's negative chamber for his parabolic then becomes the positive chamber for $P$. Wallach asserts absolute convergence on that whole open chamber for every smooth vector of the induced representation. For $t=0$, `P.positiveConeTranslate t` is this open chamber: $\operatorname{Re}\nu(H_\alpha)>0$ for every positive restricted root $\alpha$, with $H_\alpha$ trace dual to $\alpha$. Since $t$ is existentially quantified, Wallach's assertion implies the statement.

The theorem in the source does not mention the zero Levi functional's smooth topology. In Wallach's setting it is an element of $\mathrm{Wh}_{\chi}(H_\sigma^\infty)$, a continuous functional on the smooth Fréchet space of $\sigma$. `SmoothWhittaker` imposes the same continuity on the smooth vectors.
