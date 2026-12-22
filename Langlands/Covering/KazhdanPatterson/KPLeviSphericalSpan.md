# The cyclic span of a spherical vector

For a representation by continuous linear operators on a complex Hilbert space, `sphericalSpan x` is the algebraic span of all translates of a vector fixed by a subgroup. The following internal criterion extracts a single local representation even when the ambient fixed space has multiplicity.

Under `HasScalarFixedPairs`, testing each translate against every fixed vector shows that its orthogonal projection to the fixed space is a multiple of `x`. This property persists under linear combinations. If `x` is nonzero, `fixed_line` follows since projection fixes all fixed vectors. For an open subgroup, the span is smooth by stability of smooth vectors under translation.

Suppose also that the action preserves inner products and the subgroup is compact open. Any nonzero vector of the span has a translate with nonzero projection. Otherwise unitarity would make the vector orthogonal to the entire span, including itself. In a subrepresentation of the span this projection still belongs to the subrepresentation by compact averaging on smooth vectors. It is a nonzero multiple of `x`, so the subrepresentation contains the generator and equals the span. This proves `sphericalSpan.irreducible`.
