# The gallery of an affine Weyl group

`affineGallery` supplies `Gallery` for the affine Weyl group of a locally finite reflection arrangement, based at a regular point $p$. The separating set for $x,y$ consists of the affine reflections separating $xp$ from $yp$.

`separates_iff` allows a fixed defining affine root for each reflection since all such defining roots are proportional. Nonzero values of the root on three regular points then give the symmetric difference rule by signs. Finiteness follows from `finite_separatingRoots` by assigning to a separating root its reflection, using uniqueness of the coroot. Covariance is `reflectionSeparates_apply_iff`.

If an element crosses no wall, the signs of all roots stay the same. It stabilizes the chamber of $p$ and hence is the identity by `chamber_stabilizer_eq_one`, using `reflectionGalleryFreeness` and `affineReflectionGalleryGeometry`. For any other element, `GalleryGeometry.exists_wall` thus produces a separating wall of that chamber. Finally `simple_iff_wall` identifies the abstract simple steps with the wall reflections, using membership of every separating reflection in the affine Weyl group.
