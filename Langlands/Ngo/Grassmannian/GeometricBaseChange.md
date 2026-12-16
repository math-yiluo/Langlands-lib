# The affine Grassmannian after extension to an algebraically closed field

`Langlands.Ngo.GrassmannianGeometricBaseChangeStatement` is a proposition at
universe `u`. This file states it and does not prove it.

It quantifies over a finite field $k$, a field $K$ with a structure of
finite-dimensional $k$-algebra, an algebraically closed field $L$ with a
$k$-algebra structure, and an arbitrary group scheme $G$ over
$\operatorname{Spec} K[[t]]$. On commutative $L$-algebras $A$ consider

- the functor $A \mapsto \texttt{grassmannian}\ G\ (K \otimes_k A)$, the
  composite of `Langlands.GroupScheme.SmoothNormalizer.res` (an $L$-algebra
  regarded as a $k$-algebra), `Langlands.CommAlgCat.extendScalars` and
  `Langlands.GroupScheme.Loop.grassmannian G`;
- for each $k$-embedding $\sigma : K \to L$, the functor
  $A \mapsto \texttt{grassmannian}\ G_\sigma\ A$ over $L$, where $G_\sigma$ is
  the base change of $G$ along the morphism
  $\operatorname{Spec} L[[t]] \to \operatorname{Spec} K[[t]]$ given by
  applying $\sigma$ to the coefficients of power series.

The proposition asserts natural transformations $\pi_\sigma$ from the first
functor to the second, one for each $\sigma$, such that for every $A$ the map
$x \mapsto (\pi_\sigma(x))_\sigma$ is a bijection onto the product over all
$\sigma$. In other words the first functor is naturally isomorphic to the
product of the functors of framed $G_\sigma$-torsors.

The proposition asserts existence of such a family; it does not single out
the canonical one coming from the decomposition below.

## Correspondence with the source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39: with $\bar X_v = \operatorname{Spec}(\mathcal O_v
\hat\otimes_k \bar k) = \bigsqcup_{\bar v : k_v \to \bar k} \bar X_{\bar v}$
(p. 39, beginning of Chapter 3), the affine Grassmannian satisfies
$\mathcal G \otimes_k \bar k = \prod_{\bar v : k_v \to \bar k}
\mathcal G_{\bar v}$. The same formula for the local Picard functor is on
p. 42 (§3.3). Here $K = k_v$, $L$ plays the role of $\bar k$, the embeddings
$\bar v$ are the $\sigma$, and $\mathcal G_{\bar v}$ is the affine
Grassmannian of the base change of $G$ to $\bar X_{\bar v} =
\operatorname{Spec} \bar k[[t]]$. Since $k_v / k$ is separable and $L$ is
algebraically closed, $K \otimes_k A \cong \prod_\sigma A$ for every
$L$-algebra $A$, hence $(K \otimes_k A)[[t]] \cong \prod_\sigma A[[t]]$ and
framed torsors on this disjoint union of discs are families of framed
torsors on the factors. The formula is stated for functors; a presentation of
the left side over $k$ gives one of the right side over $L$ by
`Langlands.IndSchemePresentation.BaseChangeStatement`. Any algebraically
closed $L$ over $k$ is allowed, not only a chosen algebraic closure.
