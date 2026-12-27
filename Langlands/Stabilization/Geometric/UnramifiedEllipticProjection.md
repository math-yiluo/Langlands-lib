# Projecting elliptic unipotent indices

J. Arthur, *A stable trace formula I. General expansions*, §2,
pp. 30–31, describes the discrete elliptic set and the preimage
condition under multiplication by a bounded added class. Here the
unipotent part of that projection follows from the restriction of
rational unipotent labels. The result also gives surjectivity when
the added class varies.

`UnipotentSeries.ellipticIndex` uses the unipotent class statement
at the hyperspecial outside level of a series. It takes a lift to its
actual orbital basis vector in the elliptic unipotent set. By the label
equivalence statement, applying the rational label equivalence to this
index recovers the component and the local class of the unipotent
factor, hence the label of the series. This proves bijectivity.

For an enlargement from \(V\) to \(S\), assume a restriction of the
enlarged series to the original one. `Restriction.projectIndex`
transports the surjection of series indices along these bijections.
`index_product` identifies its product with the added factor using
the equality between the two descriptions of the ordinary product
row. Injectivity of the indexed product gives `product_eq_iff`,
determining both factors. Thus `elliptic_unipotent_iff` gives
\[
 a\in\Gamma_{\mathrm{ell,unip}}(V)
 \quad\Longleftrightarrow\quad
 \exists k,\ a\times k\in\Gamma_{\mathrm{ell,unip}}(S).
\]
The added factor is existential in the forward implication. The
reverse implication works for every added factor.

`RemainingElliptic` asks only about elliptic products outside the
unipotent set at \(S\). It requires a point of the orbit whose two
restrictions lie in an elliptic orbital class at \(V\) and a bounded
class at the added places. Ellipticity at \(V\) includes existence of a
rational witness bounded outside \(V\), possibly a different lift.
`projects_of_remaining` identifies the product orbit by its common
point with the given orbit. Product injectivity then recovers the
original elliptic index. The geometric hypothesis for these remaining
orbits is explicit and is not used for the unipotent result.
