# The integral subgroup of the rational pinned torus

`DiagramPinned.integralPoints` intersects the integral points of the model with the image of the ground-field points of the pinned torus. `LiePinnedIntegral.integralTorus_eq` identifies the subgroup in the ramified Lie factor calculation of Waldspurger §5.4 with this intersection. In particular the subgroup does not depend on the choice of coordinates in the extended integral model, once their comparison with the pinning is given.

The proof first establishes `mem_range_includePoint`. Suppose that the geometric extension of a ground-field point lies in the pinned torus. Galois equivariance of the inclusion and injectivity show that its geometric torus preimage is fixed. Affine Galois descent for the torus supplies a rational preimage, which maps to the original point by naturality and injectivity of scalar extension. The converse follows by extending a rational torus point.

On geometric points the model inclusion and the pinned inclusion have the same range. For one containment use the generic comparison in `LiePinnedIntegral`. For the other, use as coordinates the actual character values of a pinned point. The generic comparison supplies another pinned point with the same values on a basis, hence on every character by linearity. Characters separate split torus points, so the points agree. Intersecting the resulting range with integral points and applying the rational criterion proves the subgroup equality.

`fromPinned` uses this equality without changing the underlying rational point. `coordinates_eq` recovers its geometric coordinates from the actual torus preimage by injectivity of the model inclusion.
