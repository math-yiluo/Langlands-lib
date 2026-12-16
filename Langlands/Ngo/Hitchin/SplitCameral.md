# Restriction to the generic open and the split cameral cover

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.5, pp. 60–61, defines the open of parameters that are
regular semisimple somewhere on each fibre. The monodromy in §4.10, p. 71,
is described in §5.4.2, p. 95, using the product of the cameral curve with
the splitting cover of the outer form and the normalization of this product.

For smooth $X/B$ and a family $a$ over $S$, `factors_genericallyRegular_iff`
characterizes test maps $f:S'\to S$ over $B$ that factor through the generic
open. This happens precisely when the pullback of $a$ meets the specified
open on every fibre. The restriction formula `genericallyRegular_pullback`
turns the latter property into containment of the image of $f$ in the open.
`liftGenericallyRegular` then uses the lifting property of the open immersion,
which is a monomorphism and hence gives uniqueness.

Given $P\to X$, `splittingCover` is its pullback to the relative curve
$X_S$. The product `splitCameralCover` in the slice over $X_S$ is the fibre
product of the cameral cover and this pullback. Its two projections form a
pullback square. In the application $P$ is the finite étale cover $X_\rho$.
The construction accepts any $P$, with the following properties under
explicit hypotheses.

* The projection to the original cameral curve is étale when $P\to X$ is
  étale, by two base changes. In this case the split curve is reduced if the
  original one is reduced, by preservation of reducedness under smooth maps.
* The product is finite over $X_S$ if both the toral map and $P\to X$ are
  finite. The analogous conclusion holds for flatness. Both follow by base
  change and composition.
* For $X$ of finite type over $B$, at a field-valued parameter with both
  maps finite and reduced split curve, `splitCameralNormalization` applies
  the normalization construction to the resulting finite type scheme over
  the field. This construction concerns a single fibre.
