# Coordinates for compatible closed forms

Suppose a finite frame on an affine cover is compatible on intersections and
consists of relatively closed one-forms. Suppose also that the structure map on
global functions is an isomorphism. Then the frame gives a basis of the module
of compatible closed forms over the base ring.

The chart coordinates of a compatible form agree under restriction because the
restricted frame is a basis on each intersection. The structure sheaf glues the
coordinates to global functions. The isomorphism on global functions writes
each coordinate uniquely as a scalar from the base. `ClosedFormBasis.baseRingBasis`
packages the resulting bijective linear combination map. This supplies a
coordinate calculation for the left term of the degree-one Hodge sequence in
Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, 14 March
2021 revision, §2.1.6.
