# Torus positions under unramified integral transitivity

This is a conditional local calculation for the comparison of Halleck-Dubé,
Lemma 16.20, pp. 158–159. Write $L$ for the maximal unramified extension of
$F$, $K$ for the integral subgroup of $G(L)$ in the given model, and $y$
for a rational Lie vector. The hypothesis `UnramifiedIntegralOrbit` says
that $y$ is integral and every integral rational vector geometrically
conjugate to $y$ is obtained from it by an element of $K$.

Suppose the rational orbit of a geometrically conjugate $x$ meets the
lattice. The lemma `UnramifiedIntegralOrbit.transport` constructs an element
$d$ taking $x$ to $y$ over $L$ with every defect
$d\sigma(d)^{-1}$ integral (`IntegralTransport`). Indeed, take the inverse
of an integral transporter from $y$ to a rational integral translate of
$x$, and compose with the rational translation.

Suppose also that the model is reductive, the ambient group is locally of
finite type, and $j:T\to G$ represents the centralizer of $y$ with $T$
affine and commutative. Put $J=j^{-1}(K)$ on $L$-points (`torusUnits`).
Then `UnramifiedIntegralOrbit.fixed_iff` identifies the twisted fixed
positions for such a $d$ with

$$\{j(t)k\mid k\in K,\ t\in T(L),\ t^{-1}\sigma(t)\in J
\text{ for every }\sigma\in\operatorname{Gal}(L/F)\}.$$

The proof descends a fixed position to a rational translate using
`mem_fixedPositions_iff`. Integral transitivity then gives a representative
in the centralizer. The defect centralizes $y$ and therefore commutes with
this representative. Its integrality removes it from the fixed coset test
(`IntegralTransport.torus_test`). Conversely a torus point satisfying the
test fixes $y$ and gives a fixed position, as does its entire right coset.
