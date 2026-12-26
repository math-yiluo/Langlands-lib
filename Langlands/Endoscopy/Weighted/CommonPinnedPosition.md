# Integral tori in the common covering Levi

This module arranges the integral position for the compact torus action
of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 151–155. It retains the common covering Levi in the separate
ambient covers of the twists.

`IsLeviTorusMap.factors` promotes the cocharacter identities over the
splitting field to a morphism of the tori over the ground field. On the
split torus the coordinate cocharacters generate the points on every
test scheme. The containment in the pinned torus descends by faithful
flatness and gives the factorization.

`CoverMap.exists_pinnedPosition` starts with `IntegralPosition` in the
large neutral Levi centralizer. Its integral torus extends to the twist
and then to the ambient centralizer model. It stays maximal there by
the split-torus centralizer description. `simplyConnectedCoverModel`
lifts it to an integral maximal torus in the cover, preserving the
specified compact level. This construction works even when the
centralizer model carries an additional choice of torus.

The image downstairs lies in the smaller Levi because the standard
face contains the pinned torus. Thus the lift factors through the
covering Levi. Its projection and the projection of the pinned torus of
the common covering Levi both factor through the same torus downstairs,
the second by the cocharacter calculation and the Levi square. They
commute there. The derived subgroup inclusion and the central isogeny
reflect this commutation with a torus. The lifted map therefore
centralizes the pinned maximal torus in the covering Levi and factors
through it by self-centralization. This is `PinnedPosition`.

`Covers.exists_pinnedFamily` applies the preceding result and
`exists_pinnedModels` at every twist, assuming
`PinnedLeviExtensionStatement`. It takes the finite compositum of the
resulting splitting stages. This is still contained in the inertia
fixed field. The resulting `PinnedFamily` provides the integral models
and one field bound for all the compact class changes.
