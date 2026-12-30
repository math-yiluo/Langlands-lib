# Detection with restricted outer kernels

The expansion in `BiFiniteDensity` uses two-sided compact finiteness of
the outer tests. This auxiliary criterion for Arthur, *A stable trace
formula I*, §3, pp. 38–39 and §6, pp. 88–89 shows how to retain detection
of ordinary unitary classes under that restriction.

An `OuterFamily` of compactly supported continuous kernels is closed
under multiplication and complex conjugation at the level of individual
kernels. Given \(x,y\), some kernel must be nonzero at \(x\) and must
vanish at \(y\) if \(x\ne y\). `algebra` extends closure to the linear
span by induction. `products` takes products along any injective map
into a finite product of spaces. At a pair of points choose isolating
kernels in every coordinate. The product is nonzero at the first point
and vanishes at the second whenever any coordinate differs.

`Factors.Outer` restricts a local family to indices with finite-dimensional
span of left translates under its compact subgroup. Right finiteness is
already part of the local kernel data via involution. `forget` views a
tuple of such indices as an ordinary index. Assuming `OuterFamily` for
each restricted local family, `Realization.outer_algebra` applies the
product criterion along the inclusion of the level domain. The resulting
algebra consists of linear combinations of the involutions of the outer
kernels. `Realization.detects` applies `LevelKernel.detects_outer` to
these indices to obtain, for each ordinary unitary class, a two-sided
compact-finite outer kernel with nonzero integrated action. This step
requires no closure of the restricted family under general translations.
