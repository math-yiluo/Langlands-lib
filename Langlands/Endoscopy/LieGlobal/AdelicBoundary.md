# Adelic conjugacy of rational Lie vectors

Let $k$ be a number field, $G$ an affine group scheme over $k$,
$X,Y\in\mathfrak g(k)$ and $i:T\to G$ the represented centralizer
of $X$. Take $g\in G(\bar k)$ with $\operatorname{Ad}(g)X=Y$ and a
locally constant cocycle $z$ in $T(\bar k)$ with
$i(z_\sigma)=g^{-1}\sigma(g)$.

`AdelicBoundaryStatement` identifies two conditions.

* There is an $h\in G(\mathbb A_k)$ carrying the diagonal image of
  $X$ to that of $Y$ by the adjoint action.
* The class of $z$ satisfies `Stabilization.TwistedElliptic.IsLocallyTrivial`.
  Some representative becomes a coboundary on extending coefficients
  to $\bar k\otimes_k\mathbb A_k$.

The geometric adelic algebra carries the Galois action on its first
factor. Over this algebra $g^{-1}h$ belongs to the centralizer and gives
a trivialization. Conversely a trivialization corrects $g$ to a Galois
fixed transporter, which descends by affineness.

This is the criterion for a rational orbit to lie in the adelic fibre
of $X$ in [AdelicPoisson](AdelicPoisson.md). It is a derived step in
the passage between the two expansions in Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.9, p. 224. It concerns
one global adelic conjugator and uses no comparison with the separate
local cohomology sets.
