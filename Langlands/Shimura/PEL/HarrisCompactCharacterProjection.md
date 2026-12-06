# Finite-rank compact averaging for Harris representations

`exists_harrisCompactAverage_projection` constructs a continuous finite-translation weight on the multiplier-one compact factor. Its average in a Harris representation with central character is a nonzero finite-rank idempotent.

The density of finite-translation weights gives a dense subspace of compact-finite vectors. Since the representation is nonzero, a nonzero vector in that subspace spans a nonzero finite-dimensional orbit representation. The orbit representation is Artinian, so an atom of its subrepresentation lattice gives a finite-dimensional irreducible type. Restricting the original continuous action gives continuity on this type, and its inclusion into the Hilbert space is injective. Admissibility on the compact factor then gives finite multiplicity. Applying `exists_compactAverage_projection` to this inclusion produces the weight.
