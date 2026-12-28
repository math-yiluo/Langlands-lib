# Transporters of fixed exponentials

`Langlands.Endoscopy.Generic.SignedNormFiberStatement` applies to an
involutive automorphism $\theta$ of $\mathrm{GL}_n(E)$ over a complete,
proper, nontrivially normed ultrametric field of characteristic zero.
Let $g=\exp(cX)$ and $h=\exp(cY)$ be invertible and fixed by $\theta$,
where $c\in E^\times$. Their twisted norms are $g^2$ and $h^2$.

For each $p\in\mathrm{GL}_n(E)$ one has
$$
 p^{-1}g^2p=h^2\iff p^{-1}Xp=Y,\qquad
 p^{-1}g\theta(p)=h\iff \theta(p)=p\ \text{ and }\ p^{-1}Xp=Y.
$$
The characteristic polynomial of $g^2$ is separable exactly when the
characteristic polynomial of $X$ is. Under that condition $g^2$ and $h^2$
have the same characteristic polynomial exactly when $X$ and $Y$ do.

These assertions use the power identities and generated algebras in
`UnitExponentialAlgebraStatement`, local injectivity of the exponential,
and `BaseChange.regularCyclicBasis`. They distinguish ordinary conjugacy
of norms from conjugacy of the fixed exponentials under the fixed group.
In particular they apply to the signed involution. Invertibility is enough
for the assertions even when no bound on the matrix norm is specified.
