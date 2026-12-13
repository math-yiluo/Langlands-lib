# Infinitesimal rigidity after scalar extension

`SimilitudeRigidPoint` applies the kernel condition of `SimilitudeRigidAction`
to conjugation by a constant dual-number point. Conjugation of the original
point preserves this condition. It descends along the base-change comparison
by naturality for reduction and constant inclusion. It also descends along
extension to the algebraic closure by injectivity on both coefficients of a
dual number and on affine points.

For a point with torus centralizer, the extended point belongs to the extended
torus since it commutes with itself. This torus splits over the algebraic
closure. `similitudeRigidAction_split` therefore applies over any further
coefficient algebra. Naturality of the point comparisons gives the stated
result for the original group scheme.
