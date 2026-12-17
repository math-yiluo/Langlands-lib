# Vector bundle gluing in families of marked curves

Let $X$ be a smooth separated curve over a perfect field $k$. Choose a
finite set of closed points and a formal coordinate at each. For a
$k$-algebra $R$, `FamilyDisc.BundleData` consists of finite locally free
sheaves on the complement of the marked fibres and on the disjoint union
of the discs, identified on the disjoint union of the punctures. At $x$
the disc has ring $(k(x)\otimes_k R)[[t]]$ and its puncture is obtained
by inverting $t$. Morphisms are compatible linear maps.

`bundleRestriction` restricts an actual finite locally free sheaf on
$X_R$ to these data. `bundleChange` uses the morphism of spans from
[`FamilyDisc.change`](FamilyDiscChange.md) for an arbitrary map
$A\to B$ of coefficient algebras. `bundleRestrictionIso` identifies
these two operations in either order. The parameter
`CartierDiagramStatement` supplies the map of punctures to the complement
and the Cartier square property used in the construction.

Given [`BundlePatch.CartierStatement`](../AlgebraicGeometry/BundlePatch.md),
`bundleGluing` upgrades the restriction functor to an equivalence.
`bundleGluingIso` applies
[`BundlePatch.glueIso`](../AlgebraicGeometry/BundlePatchChange.md)
to the two marked families. It compares pullback of the glued bundle
with gluing after applying `bundleChange`, naturally on all linear maps.
This specialization keeps the two Cartier statements as explicit arguments.
