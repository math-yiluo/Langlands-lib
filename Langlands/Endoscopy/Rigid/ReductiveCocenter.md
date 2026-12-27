# The two cocenters of a rigid object

The module derives a torus comparison for the uniqueness argument. Suppose \(q:G\to\bar G\) is the fppf quotient by the central subgroup \(Z\) of a valid object, and \(\bar G_{\mathrm{der}}\) is simply connected.

## Construction

In `exists_cocenter` the map on derived groups is a central isogeny by the centrality of the kernel of \(q\). Its target is simply connected and its source semisimple, so it is an isomorphism. In particular the source is also simply connected (`Cocenter.sc_source`). Choose cocenter quotients \(f:G\to S\) and \(b:\bar G\to\bar S\) by the respective derived groups. The composite \(bq\) kills the kernel of \(f\), so fppf descent gives a morphism of tori \(q_S:S\to\bar S\) with \(q_S f=bq\). `Cocenter` records the two quotients, this square, and the derived group data.

## Validity of the torus object

The restriction of \(f\) to \(Z\) is monic. Indeed, a point of \(Z\) in the derived group maps to the identity under the isomorphism on derived groups. The argument in `Cocenter.mono` works on arbitrary test schemes.

Over an algebraically closed field, \(q_S\) is surjective on points by surjectivity of \(q\) and \(b\). Lift a point of its kernel to \(x\in G\) along \(f\). Then \(q(x)\) belongs to \(\bar G_{\mathrm{der}}\). Lift it through the derived isomorphism to \(d\in G_{\mathrm{der}}\). Now \(d^{-1}x\) lies in \(Z\) and still projects to the given point. The converse follows from the square. This proves `Cocenter.valid` for the object with inclusion \(fz\) and quotient \(q_S\).

Finally `cocenterClasses` with `torusFundamental` gives bijectivity on algebraic fundamental groups for each of \(f\) and \(b\) over the separable closure. These are `Cocenter.fundamental_bijective` and `Cocenter.fundamental_bar_bijective`.
