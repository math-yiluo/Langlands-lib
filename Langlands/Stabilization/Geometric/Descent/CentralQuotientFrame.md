# Descending frames along the common central torus

The central data in Arthur, *A stable trace formula II. Global descent
formulas*, §1, pp. 11–13, motivate the following construction. It applies
to a multiple group $H$ over a field of characteristic zero with induced
central torus $W$. `QuotientFrame.extension W` constructs a central
extension from $H$ to the family of component quotients, preserving the
component indices.

First, `exists_quotientIso` applies uniqueness of fppf quotients after an
isomorphism of sources respecting their embedded kernels. Over a cover,
`exists_localQuotientIso` applies this construction to the base changes
of the groups and translates the resulting isomorphism back to a family
on all relative test points. The two actions commute with projection on
test points by the defining equation of the quotient comparison.

Each frame isomorphism respects the embeddings of $W$. The construction
therefore defines `QuotientFrame.iso` for every pair of components. The
quotient component uses the original simply connected group, so `frame`
keeps the original lifted isomorphisms and Galois cochains. The lifting
square follows from the projection identity in `CentralQuotientComponent`.
To check the conjugation and composition identities on arbitrary quotient
points, `exists_epi_lift` pulls back the relevant quotient projection.
After this epimorphic change of test, the desired identities follow from
the original frame identities and naturality. The same argument shows
that an inner change of frame descends with the same cochain change.

`multiple` takes the whole inner class of one such frame. `frame_mem`
shows that every frame in the original class descends into this class.
The extension uses identity maps on the simply connected groups.
The K-condition and local product data are separate from the construction
on multiple groups.
