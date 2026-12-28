# Regular charts and the ratio of two lifts

This is the Lie algebra counterpart of the comparison of tori used in
`TransferFactor.TorusTransportFields`. The data come from
`LieTrace.OrdinaryGeometry`. The argument uses the full centralizer
represented by a `RegularChart`.

## Charts

Two charts $X,Y$ of the same Lie point represent the same subgroup functor.
`RegularChart.exists_iso` uses uniqueness of representing objects to obtain
an isomorphism commuting with the inclusions. On dual numbers the inclusion
is injective, so the isomorphism also takes $X.t$ to $Y.t$.
`RegularChart.geometricPoint` extends this torus coordinate to $K$ and
views it in the Lie algebra of the base changed torus. This construction
commutes with morphisms carrying the specified coordinate, by naturality of
the differential and base change.

Suppose that the ambient group is smooth and locally of finite type.
`RegularChart.normalizer_of_fixes` says that a normalizer over $K$ fixing
this geometric coordinate lies in the torus and induces the identity there.
Differentiating the normalizer equation gives the adjoint stabilizer
equation in the ambient Lie algebra. Under the equivalence for base change
this is precisely membership in the original Lie centralizer on $K$-points.
The chart represents that centralizer. Torus points centralize the torus,
so the induced automorphism is the identity.

For a rational torus isomorphism realized on points by conjugation by $g$,
Galois equivariance implies that $g^{-1}\sigma(g)$ centralizes the source
torus on $K$-points. Over separably closed $K$, `baseChange_comp_innerIso`
identifies the corresponding action on the torus scheme with the identity.
Applying the preceding result gives `RegularChart.galois_mem_of_conj`.

## Target tori and their preimages

For two diagrams $d,e$ over the same $(y,x)$ put $g=e.\mathrm{lift}\,
d.\mathrm{lift}^{-1}$. `Diagram.TorusComparison` consists of isomorphisms
$\phi$ of the target tori and $\phi_{\mathrm{sc}}$ of their preimages in
the cover, acting on $K$-points by conjugation by the image of $g$ and by
$g$ respectively, with $\phi$ carrying the given Lie coordinate.

For $K$ a separable closure and $S$ smooth, `nonempty_torusComparison`
constructs these data. If $\psi$ identifies the charts of $x$, then
$\phi=b_e\psi b_d^{-1}$ carries the required coordinate. The equations
`inner` of the two diagrams cancel the common twist and give the point
identity. The Galois condition above and surjectivity of $\phi$ on points
allow `exists_scTorusIso_of_conj` to give the isomorphism in the cover.
Finally `TorusComparison.rootValue` follows by evaluating the differential
of the pulled-back character on the geometric coordinate.
