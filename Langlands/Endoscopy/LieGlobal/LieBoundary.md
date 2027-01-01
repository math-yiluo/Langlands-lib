# Rational classes and the boundary of a Lie transporter

Let $k$ be a field of characteristic zero, $G$ an affine group scheme
locally of finite type over $k$, and $X\in\mathfrak g(k)$. Suppose
$i:T\to G$ represents the scheme centralizer of $X$.
`LieBoundaryStatement` gives a bijection

$$
\mathrm{LieClasses}(\bar k,X)\ \simeq\
\ker[H^1(k,T)\longrightarrow H^1(k,G)].
$$

The kernel is the inverse image of the neutral class in a pointed set.
Both cohomology sets use locally constant cocycles for the absolute Galois
group acting on discrete geometric points. The left side consists of the
rational conjugacy classes in the geometric orbit, expressed using fixed
geometric points as in [StableClasses](StableClasses.md).

For every $g\in G(\bar k)$ for which $\operatorname{Ad}(g)X$ is fixed,
the image of its rational class has a representative $z$ satisfying
$i(z_\sigma)=g^{-1}\sigma(g)$ for every $\sigma$. This convention uses
the left action of $G$ on its Lie algebra.

This is a specialization of `StableOrbit.ParametrizationStatement` to
the adjoint action with a represented stabilizer. The inclusion identifies
$T(\bar k)$ equivariantly with the stabilizer, and the Galois orbit map
of each geometric group element is locally constant by finite type.
The formulation in terms of `Stabilization.TwistedElliptic.GaloisH1`
allows one to test the resulting classes for adelic triviality when
counting the rational terms in Waldspurger, *Le lemme fondamental implique
le transfert* (1997), §10.9, p. 224. This bijection precedes the restriction
to any one adelic class.
