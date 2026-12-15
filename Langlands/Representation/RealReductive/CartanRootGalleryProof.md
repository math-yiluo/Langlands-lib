# Ordering the positive Cartan roots

`Langlands.RealReductive.cartanRootGallery` proves `CartanRootGalleryStatement`. Each nonzero label is a root since its basis vector is nonzero. Its opposite occurs by taking the opposite vector in a root triple supplied by `cartanWallFactor`. Uniqueness of each nonzero root index makes this correspondence a bijection between positive and negative indices.

By `hasReducedCartanRoots`, proportional roots coincide up to sign. Two initially positive indices cannot be opposites, so the positive labels lie on distinct rays. Apply `orderedRootWalls` to those labels. Use its enumeration and the opposite bijection for the two orderings and choose the corresponding triples.

Separation from zero implies that each index either has zero label or occurs in one of the two orderings. Zero labels vanish throughout. On initially positive indices the chamber and wall signs follow directly from the ordered wall formulas. On initially negative indices they follow by negation. Comparing these signs proves the crossing condition at each position and gives the required final chamber, including when there are no roots to cross.
