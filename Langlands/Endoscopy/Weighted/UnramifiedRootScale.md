# Unramified root coordinates and the valuation of the scale

In the exceptional pair calculation of Halleck-Dubé, Lemma 16.21,
pp. 159–160, one needs to track a simple pole under Galois transport.
This module descends the scalar of `PairRootTransport` to the inertia
fixed field $L$ in the separable closure $\Omega$ and computes its
valuation for integral conjugators.

An `UnramifiedCoordinate` for a toral model and a root consists of a
geometric `RootCoordinate` equivariant under inertia and an evaluation
over $L$ agreeing with it after extension. Under the integrality
hypothesis on the local Levi, the evaluation belongs to the unramified
model subgroup exactly when its parameter has nonnegative valuation.
`upperChart` and `lowerChart` obtain these data from a fixed integral
root lift for the given root and its opposite, respectively.

Let $X,Y$ be such coordinates and let $\tau$ restrict to $\sigma$ on
$L$. Suppose the corrected permutation of a `DefectAction` for $\tau$
takes the root of $X$ to the root of $Y$. Assume a regular Cartan
element, an integral local Levi and a point $n$ in the unramified model
subgroup inducing the specified torus isomorphism geometrically.
`UnramifiedCoordinate.transport` gives $c\in L^\times$ with
$$
  \nu(c)=0,\qquad
  n\,\sigma(X(s))\,n^{-1}=Y(c\,\sigma(s))\quad(s\in L).
$$
At $s=1$ the geometric point on the right is defined over $L$. Inertia
equivariance and injectivity of the geometric coordinate force its
parameter to be fixed by inertia. Injectivity of extension on points
then gives the formula over $L$. The model subgroup is Galois stable,
so integrality of $s$ is equivalent to integrality of $c\,\sigma(s)$.
Testing $1$ and $\sigma^{-1}(c^{-1})$ and using invariance of valuation
gives nonnegative valuation for both $c$ and $c^{-1}$.
