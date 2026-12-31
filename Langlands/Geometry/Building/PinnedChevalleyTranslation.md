# Root values in a translated pinned Chevalley apartment

Let \(P\) be the given parahoric building datum and \(p\) a split pinning.
Suppose conjugation by \(g\) carries the pinned torus to \(P.S\) via \(e\).
Write \(E\) for the induced isomorphism of character lattices in the same
direction. For an additive real functional \(v\) on the pinned character
lattice, `exists_pinned_root_values` finds one point \(x\) of \(P\)'s
apartment with
\[
  x_{E\alpha}\bigl(g u_\alpha(s) g^{-1}\bigr)
    = \nu(s) + v(\alpha)
\]
for every pinned Chevalley root parametrization \(u_\alpha\) and every
field element \(s\). Here \(\nu\) is `algebraicExtensionAddValuation F F`,
with value \(+\infty\) at zero.

The pinned Chevalley apartment uses this valuation and `localFieldOrder`
on nonzero elements. They agree on units of the field, and the order is
additive on products. The valuation takes at least three distinct values,
as seen on zero, one and a uniformizer. These facts allow the use of
`chevalleyApartment` and its origin. The origin gives the value \(\nu(s)\)
on every pinned root line. The evaluation theorem `exists_eval_eq` for
the split torus realizes \(v\) by an apartment translation vector.
Translating the origin adds \(v(\alpha)\) to each root value.

The apartment torus of \(P\) is maximal by transport of the pinned maximal
torus. Uniqueness of the apartment data for a split maximal torus identifies
the transported Chevalley apartment data with \(P\)'s apartment data.
`apartmentTransportEquiv_value` therefore gives the displayed formula
at the transported point.

`exists_pinned_root_coordinates` also gives reducedness and indexes the
transported relative roots injectively by the pinned root indices.
Indeed, `relativeRoots_image_of_transport` identifies the relative roots
with the image under \(E\) of the pinned roots. A doubled root would pull
back to a doubled pinned root, contrary to `SplitPinning.hasNoHigherRoots`.
The inverse commuting square for the torus and group isomorphisms
transports torus equivariance and identifies the root subgroup functor
represented by each conjugated parametrization. Composition of the
rational point maps then gives the value required by `IsRootCoordinateAt`.
