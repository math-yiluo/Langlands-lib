# Compact translates of density operators

For an endomorphism $a$ of smooth tests, `leftOperatorOrbitSpan` and
`rightOperatorOrbitSpan` are the complex spans of $\tau(k)a$ and $a\tau(k)$
respectively, where $\tau(k)f(x)=f(xk)$ and $k$ runs through the maximal
compact subgroup $K$. The map `compactDensityMap` sends a continuous function
on $K$ to its convolution operator for normalized Haar measure.

For a compact-finite density $h$, both spans of its operator are finitely
generated. Left and right invariance of Haar measure identify the products
with operators for translates of $h$. The left translates lie in a
finite-dimensional space $W$ by `IsKFiniteDensity`. The right translates are
images of evaluations under the linear map
\[
 W^*\longrightarrow \mathbb C^K,\qquad
 \ell\longmapsto (x\mapsto\ell(y\mapsto h(xy))).
\]
The proof lifts the finite span bounds to continuous functions by injectivity
of the inclusion into all functions, then maps them to operators.
Right translation also preserves the defining left finiteness by precomposition.
Consequently right multiplication of an enveloping operator times a density
by $\tau(k)$ still gives an element of the distribution algebra.
