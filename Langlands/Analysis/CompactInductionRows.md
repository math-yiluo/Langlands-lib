# Rows of integrated operators in a compact picture

`CompactInductionCoordinates μ ν η` consists of a map $k:X\to G$ and a
map $j:X\times P\to G$ pushing the product measure $\nu\times\eta$ to
$\mu$. This abstracts the integration formula with a compact factor on
the right. For an inversion invariant measure given instead by
$\mu=c\,j_{0*}(\eta\times\nu)$, `ofInverseMap` uses $k_0(x)^{-1}$,
$j_0(p,y)^{-1}$ and the rescaled measure $c\eta$. This applies to the
order of factors in `ArchimedeanParabolicHaarDataStatement` when the
coordinate map is measurable and the two factors have s-finite measures.

Let $\omega(p)$ be bounded linear operators on a complex Banach space $F$.
The action of the kernel entry `row` on $w\in F$ is the Bochner integral

$$\int_P f(k(x)^{-1}j(y,p))\,\omega(p)w\,d\eta(p).$$

`Covariant` requires a family $\phi(g)\in C(X,F)$ to satisfy
$\phi(k(x)^{-1}j(y,p))(x)=\omega(p)v(y)$ for every $x$, almost every $y$
and then almost every $p$. The operators may incorporate both a weight
and a character. No group law on the coordinate parameter is needed.

For compact $X$, left invariant $\mu$ and s-finite factors, `integral_row`
evaluates the integral of $f\phi$ at $x$ by integrating the rows applied
to $v(y)$ over $y$. Assuming integrability in the uniform norm, the proof
moves evaluation through the integral, pulls back by the left translate
of $j$, and uses Fubini and covariance. Injectivity of $j$ is unnecessary.

`integrated_row` gives this formula almost everywhere in $x$ for the image
under a bounded map $J$ of an integrated isometric action on a vector $z$.
It assumes $J(\pi(g)z)$ is represented in $L^2$ by $\phi(g)$. For continuous
compactly supported $f$ and a continuous orbit in the uniform norm,
`integrated_row_of_continuous` supplies integrability when $\mu$ is finite
on compacts. These results derive the row formula from orbit covariance,
leaving the construction of the representation and the orbit to applications.
