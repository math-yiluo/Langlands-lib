# Projection of transporter differences to the Weyl quotient

Let \(K/F\) be a field extension in one universe, and let \(i:T\to G\)
and \(j:S\to G\) be homomorphisms from commutative group schemes over
\(F\). Suppose that a point \(g\in G(K)\) transports \(i_K\) to \(j_K\)
via a specified isomorphism \(T_K\simeq S_K\). The function
`torusTransporterWeylCocycle F K i j hg` sends \(\sigma\in\operatorname{Aut}_F K\)
to the class of \(g^{-1}\sigma(g)\) in `relativeWeylGroup` of \(i_K\).
The quotient is formed from normalizer and centralizer points as defined
by their actions on the morphism \(i_K\). For a maximal torus of a connected
reductive group over \(K\), `maximalTorusCentralizer` identifies the
centralizer with the image of the torus.

This construction is derived from
[`inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters`](TorusConjugatorGaloisCocycle.md)
by the quotient map in the [relative Weyl group](RelativeRoots.md).
It uses the actual point and transporter equation. It requires neither
maximality nor a splitting hypothesis and makes no identification of
functions arising from different choices of transporter.

For an algebraic extension and an affine group locally of finite type,
`GaloisPointComparison.exists_finite_fixing_rationalPoints` gives a single
finite intermediate field whose fixing subgroup fixes a given finite
family of points. As in the coordinate argument of
[`ComponentGaloisContinuityProof`](../ComponentGaloisContinuityProof.md),
`IdentityComponent.exists_finite_fixing_algHoms` applies to the maps on
affine coordinates of the given points. Injectivity of the coordinate
and coefficient comparisons transfers the equalities to `rationalConjugate`.
This is the finite-family argument also used in
[`UnramifiedCoefficientFiniteOrbits`](../../Geometry/Building/UnramifiedCoefficientFiniteOrbits.md).

`torusTransporterWeylCocycle_finite_fixing` applies that result to the
singleton family with value \(g\). On the resulting fixing subgroup,
\(g^{-1}\sigma(g)=1\) already in the normalizer, hence its class is trivial.
The crossed-homomorphism law needs the action on the quotient and is separate
from this finite-field assertion.
