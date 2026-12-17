# Weighted Lie integrals by rational class

Halleck–Dubé, [§16.1, Definition 16.1 and Proposition 16.3, pp. 149–150](https://arxiv.org/pdf/2611.26750v1#page=149),
expresses a local weighted integral using ordinary Levi classes and ambient integration.
The distinction matters for a proper Levi. Let $M$ be the geometric Levi group acting
on the geometric Levi Lie algebra $X$, let $x$ be a Galois-fixed point of $X$, and
write $G$ for the **rational ambient** group acting on its Lie algebra $L$ over $F$.

`LieClassPoints M x` selects transporters $h_c$ from the base point, one over each
`StableOrbit.RationalClasses M x`. The endpoint $h_c x$ is fixed by Galois.
The function `LieClassPoints.point` uses an embedding of the fixed points into $L$
to give the points $y_c$ for integration. `ofOrbitalFamily` retains just the
representatives and their class condition from a Levi [orbital family](../StableOrbit/Orbital.md).
The quotient measures in the following sum live on the ambient quotients.

For any finite index type, `lieClassSum` forms

$$
 \sum_c w(c) |D_G(y_c)|_F^{1/2}
 \int_{G_{y_c} \backslash G} \mu(\operatorname{conv}\{Y_{c,P}(g)\}_P)
                   f(g^{-1} y_c)\,d\nu_c(g).
$$

Each term uses [weightedLieIntegral](HyperspecialUnit.md). The determinant is that of
$\operatorname{ad}(y_c)$ on $L/\ker\operatorname{ad}(y_c)$ and $|\pi|_F=q^{-1}$.
For the cited application $x$ is the Kostant image of a generically ambient-regular
Levi parameter, $f$ is `ActionOrbital.unitTest` of the integral Lie lattice, the vertices
are the projected negatives of the local heights, and $w(c)$ is the class coefficient
with $\Delta_{IV}$ omitted. The definition accepts the test, vertices, measures and
class weights as arguments. It makes no comparison of transfer factors and supplies
no convergence or regularity assertions. As usual for the Bochner integral in Lean, a
nonintegrable integrand gives zero.

`LieClassChangeStatement` isolates the representative independence needed in this
class expansion. Suppose $r x=y$ and a Lie algebra automorphism takes $x$ to $y$.
Assume that $[g]\mapsto[r g]$ gives a measure-preserving measurable equivalence of
the two quotients and that the new vertices there differ by a common translation
at each coset. The statement asserts equality of the two single-class integrals for
the same test and real Haar measure. The Lie algebra hypothesis gives conjugate
bracket maps on the centralizer quotients. The change of variables preserves the
inverse orbit point and translations preserve hull volume. This conditional statement
is derived from the class expansion and the [weight transport law](ArthurWeight.md).
