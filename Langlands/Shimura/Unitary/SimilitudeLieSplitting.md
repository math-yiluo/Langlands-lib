# The unitary Lie algebra and the scalar line

Let `σ` be an algebra involution over a field `k` of characteristic different from two,
with injective scalar map to the algebra. `lieMultiplierHom` is the differential of the
similitude multiplier, as a Lie algebra homomorphism, and its kernel is the skew part of
the algebra. The existing commutator calculation shows that the multiplier differential
vanishes on brackets.

`lieScalarSection` sends `c` to `(c/2)·1`. Applying the multiplier differential to this
central element recovers `c`. Subtracting the scalar part gives `unitaryLieProjection`,
a Lie homomorphism to the skew part, because all mixed scalar brackets vanish.
`similitudeLieSplitting` combines this projection with the multiplier differential.
Its inverse adds the scalar section to the skew element. The two formulas show directly
that the map is bijective and respects brackets.

`commute_unitaryLieProjection_iff` records how the splitting interacts with a
centralizer. The removed scalar part commutes with every element of the algebra, so
the projection preserves the commutation equation. These are internal Lie algebra
consequences of `Langlands.Shimura.Unitary.SimilitudeLieAlgebra`, used to compare
relative cohomology after extending the coefficient system to the similitude group.
