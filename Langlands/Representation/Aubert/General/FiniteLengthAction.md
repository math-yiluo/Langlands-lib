# Restricting smooth functors to finite length

`SmoothRep.finiteLengthProperty` uses finiteness of length over the complex
group algebra. A retract inclusion is injective, so the property is stable
under retracts. The full subcategory retains all the intertwiners between
its objects. `finiteLengthAction F hF` restricts any functor preserving this
property. It inherits additivity and complex linearity when available.
`ExactOnFiniteLength` tests short exactness on the underlying maps. A functor
preserving short exact sequences of finite-length objects passes this test
on restriction.

The faithfulness criterion is a general consequence of the properties used
in AGIKMS v3, Appendix B, Theorem B.2.3(1),(3), pp. 158–159. Suppose an
additive functor preserves finite length, short exact sequences there and
irreducibility. To prove faithfulness, take the difference of two maps.
If it is nonzero, its image is a nonzero finite-length object and admits
an irreducible quotient. The two surjections onto the image and then the
quotient remain surjective by applying exactness to their kernels. The
image inclusion remains injective by applying exactness to its cokernel.
Lift a nonzero vector from the transformed irreducible quotient along the
two surjections. Its image under the transformed difference is nonzero.
This proves `PreservesFiniteLengthShortExact.faithful`. The argument uses
only nonvanishing on irreducibles for `map_ne_zero`.
