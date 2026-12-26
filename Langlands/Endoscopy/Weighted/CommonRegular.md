# Regularity of the common classes at each twist

In Waldspurger, *Le lemme fondamental pondéré pour l'endoscopie
tordue*, §5.4, pp. 153–155, the regular representatives used in the
centralizers vary with the twist, while the Lie classes used to index
them can be chosen on a common Levi. This module derives the regularity
and centrality facts needed for this construction from the geometry of
the two ambient inclusions.

Fix a matching construction `T`, an attached twist `N`, a geometric
alignment of `T.lower.incl` with `N.large`, and a refinement `R₁`.
Restricting the alignment to the smaller face gives two consequences of
`CommonAmbientVectors` and `AlignedToral`. The image `N.vector q` of
every representative has nonzero discriminant and maximal torus
stabilizer. The image of the shift `R₁.Z₀` has zero Lie bracket with
every vector of the ambient connected centralizer.

`aligned_derived_cover` lifts the geometric comparison to the simply
connected covers of the derived groups. Over the extension field,
`LeviPreimage.lift` gives an isomorphism of these covers. To check that
it intertwines the two maps out of the common group, compose with the
central isogeny and the inclusion of the derived group. The two squares
and the downstairs alignment give equality there. The inclusion is
monic and cancellation through the central isogeny applies because the
source remains connected reductive.

`aligned_cover` applies this argument to any `N.CoverMap`. Its two
squares come from the matching construction and `CoverMap.comp`.
`cover_regular` then transports the regular toral class on the ambient
cover to the image of each `R₁.point k` in this twist's cover. This
argument permits a central torus in the covering Levi.

Finally `standardChart` uses `CoverMap.exists_chart` with these three
facts to choose a chart at each ordinary class, with the prescribed
vector and inclusion and a measure giving the compact subgroup volume
one. The character and twist coefficients are parameters of the
alignment. No transfer factor identity is required for this choice.
