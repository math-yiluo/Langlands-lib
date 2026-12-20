# Toral coordinates on the support of the Lie unit

Let \(F\) be a nonarchimedean local field and \(K=F^{\rm sep}\).
Let \(B\) be a flat affine group model of finite type over the valuation
ring, with a specified identification of its generic fibre with \(G\).
The Lie lattice here is the image of the model Lie module, as in
`RationalLie.lattice`. Let \(j:T\to G\) become a closed immersion over
\(K\), with \(T_K\) a split torus.

`ToralIntegralStatement` asserts the following implication. Suppose
\(x\) lies in this Lie lattice and
\(\operatorname{Ad}(g)x_K=dj(\xi)\) for \(g\in G(K)\) and
\(\xi\in\operatorname{Lie}(T_K)(K)\), using the tangent base change
identification. Then
\[
  v_K(d\chi(\xi))\geq 0\qquad(\chi\in X^*(T_K)).
\]
The differential is the coefficient of the dual number variable in
the value of the character on the tangent point. The valuation is the
extension of the additive valuation on \(F\). This assertion needs
neither regularity of the reduction nor a split torus over \(F\).

The motivation is the support of the inflated hyperspecial test in
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §8.5, p. 1815, and the Lie lattice indicator and
rational class decomposition in Halleck-Dubé, §16.1, pp. 149–150.
The assertion above is a separate algebraic criterion for this support.
It is formulated for arbitrary such models so that it applies before
normalization of the test or of Haar measures.

## Effect on rational classes

`GeometricLie.conjugate_point` proves a transport identity over any
Galois extension \(K/F\). Let \(i:M\to G\) be a group homomorphism
with \(M\) affine and locally of finite type. For a rational Lie vector
\(y\) of \(M\), let \(d\) be the chosen transporter for a rational class
in its geometric orbit. Its endpoint maps to the rational point
`GeometricLie.point` in the ambient Lie algebra. After applying
\(g\in G(F)\) to that point, the conjugator
\(i(md^{-1})g_K^{-1}\) takes its extension to
\(di(\operatorname{Ad}(m)y_K)\) for any \(m\in M(K)\).
The proof commutes extension with the adjoint action and the differential,
uses `extend_endpoint`, and cancels the two inverse actions.

`GeometricLie.integral_of_point_mem` applies this identity over the
separable closure with \(j_0:T\to M\) and \(j=i\circ j_0\). Assume the
toral integrality assertion above, and suppose \(m\) takes \(y_K\) to
\(dj_0(\xi)\). Let \(X\) represent the given regular parameter \(b\),
with values \(X(\lambda)=d(e\lambda)(\xi)\) under a character lattice
identification \(e\). If one rational conjugate of one such point lies
in the ambient Lie lattice, the chain rule and the assertion give
nonnegative valuation for every \(X(\lambda)\). The equivalence
`RegularParameter.integral_iff` then gives \(b\) integral. This is
the implication needed to exclude nonintegral parameters from the
support, class by class.
