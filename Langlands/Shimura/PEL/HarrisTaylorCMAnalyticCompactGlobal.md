# Compact and ordinary analytic étale complexes at a CM level

The CM representability hypothesis supplies smooth schemes with actual closed
projective immersions at the small levels. `cmFieldOverTower_projective`
base changes the immersion along the specified extension of the CM field.
For a complete nontrivially normed nonarchimedean extension \(K\), the
projective compactness theorem gives `cmFieldAnalyticLevel_compactSpace`
for the underlying space of the corresponding analytified level. This
uses the represented level and its existing separated analytification.

For the scalar extension to the completed maximal unramified field, the
projection of underlying spaces to the compact local analytic level is
proper. The inverse image of the whole local space is compact. The
underlying-space comparison with the semilinear unramified tower transports
this compactness to that tower. Under the coefficient-action continuity
premise, its Hausdorff property is part of the semilinear space
construction. `cmUnramifiedSemilinearGSpaceLevel_isCompactHausdorff`
supplies both properties for this space.

Fix a small level and an inverse system of module sheaves on its original
algebraic étale site over a coefficient ring \(R\). Under the small-index
étale comparison used to construct analytic coefficient pullback, the
system gives coefficients on the base-changed analytic level. The chosen
common geometric point field realizes every analytic point. Compactness
and this surjectivity identify the compactly supported and ordinary
derived global sections via the support inclusion.
`cmFieldAnalyticCompactGlobalComplexIso` applies this natural isomorphism
to the entire coefficient diagram. In particular it commutes with the
given transition maps. The algebraic coefficients use a ring and modules
in universe zero. The analytic modules and the geometric point field
have carriers in universe one, with scalars lifted through `ULift`.

The projective compactness input is the projective case of Berkovich,
*Spectral Theory and Analytic Geometry over Non-Archimedean Fields* (1990),
Theorem 3.4.8(ii), p. 67. The support inclusion uses Berkovich, *Étale
cohomology for non-Archimedean analytic spaces* (1993), §5.1, p. 96.
Harris, *Galois properties of cohomological automorphic forms on GL(n)*
(1999), Proposition 4.4, pp. 309–310, uses the cohomology of the Shimura
variety at level \(K(N,m)\) with coefficients in the constant étale sheaf of
a free \(\mathcal{O}/\ell^m\mathcal{O}\)-module. On p. 311 the level \(K(N)\)
is fixed and \(m\) varies: the reductions modulo \(\ell^m\) form an inverse
system of lisse étale sheaves on \(S_{K(N)}\). The inverse diagrams `M` above
are diagrams of this shape on the original algebraic étale site of a
represented level. The isomorphism concerns the analytic étale complexes of
the analytified level. Relating them to the algebraic étale cohomology of the
Shimura variety requires a comparison theorem that this module does not
provide.
