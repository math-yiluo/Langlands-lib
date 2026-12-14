# Splitting off one finite place in determinant norm one

Let $H$ be the adelic general linear group of positive rank with determinant of norm one. The continuous homomorphism `kpTracePlaceProjection` evaluates an element of $H$ at a finite place. Its section `kpTracePlaceInclusion` inserts a local matrix as a single coordinate in the restricted product and then divides by a positive archimedean scalar to correct the determinant norm. The positive scalar has trivial finite coordinates, so the composite on the local group is the identity.

The section commutes with the kernel of evaluation. Before normalization this follows coordinate by coordinate, and the correcting scalar is central. `kpTracePlaceSplit` therefore obtains a topological group isomorphism from the product of the local general linear group and that kernel onto $H$, using `splitProjectionMulHomeomorph`.

`kpTracePlaceSplit_rational` identifies the first coordinate of each rational matrix with its base change. `kpTracePlaceSplit_exceptional` applies this splitting to the orbital vanishing criterion `kpTraceExceptionalZero.global`. It assumes the indicated factorization of the global test on the exceptional orbits and local vanishing for the first factor.
