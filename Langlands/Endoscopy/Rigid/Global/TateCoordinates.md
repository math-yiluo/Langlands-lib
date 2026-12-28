# Recovering the included local entry from a product

This module proves the coordinate calculation for the second component
of the Tate diagram used in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §§3.1 and 3.3.
Fix $i\le j$ with the smaller field $E$ included compatibly in $L$, and
write $P:Q_j\to Q_i$ for the map of global quotients. Write $I$ for the
inclusion of idèles and $D_j$ for the upper local quotient at the chosen lift.

For each coset $b$ above the identity coset downstairs, let $f(b)$ be a
representative in $\ker P$. To compute $\prod_b f(b)y$, take a coordinate
$\pi$ at an upper place $x$. Suppose the chosen place $w$ has stabilizer
$D_j$ under the identification of $Q_j$ with the Galois group. Suppose
also that the translate by $g$ of $y$ agrees at $x$ with the translate of
$I(a)$ when $g$ pulls $x$ back to $w$, and is trivial at $x$ otherwise.

`coordinate_product` shows that this product has coordinate $\pi(I(a))$
provided $x$ can be pulled back to $w$ by an automorphism over $E$ whenever
this coordinate is nontrivial. Indeed such automorphisms lift to $\ker P$
by compatibility of restriction (`exists_kernel`). If some $q\in\ker P$
pulls $x$ back to $w$, all elements doing so are in the same coset $qD_j$,
by the composition rule for pullbacks and the stabilizer hypothesis.
Only its representative contributes, and this representative fixes $I(a)$
by `include_smul`. If there is no such $q$, all factors and the desired
coordinate are trivial.

For a finite place let $a$ be an idèle concentrated at the chosen prime of
$E$, and let $y$ retain just the coordinate of $I(a)$ at the chosen prime
of $L$ above it. `finite_product` applies the calculation using the
identification of the decomposition homomorphism's image with the prime
stabilizer. The coordinate formula for inclusion restricts the support to
primes above the chosen lower prime. Galois transitivity supplies the
required automorphisms. Transport of coordinates by the completion
isomorphisms gives the two cases for a translated factor. The infinite
parts remain trivial. `finite_comparison` applies this identity to each
entry of the lower fundamental cocycle. The lies-over assertion and the
local coboundary identity are the two conclusions of its hypothesis
`TateFiniteInflationStatement`.
