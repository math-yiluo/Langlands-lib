# Assembling lower rank parameters

`KPLowerBlockProduct` is an almost everywhere Euler polynomial identity for a system of positive rank and a product of at least two positive rank systems. Each system may omit its own finite set of places. This is an internal intermediate condition for passing from a Levi decomposition to `KPIsobaricBlockProduct`.

`rank_lt` chooses a finite place outside all exceptions, using infinitude of the finite places of a number field. The degree of the product is the sum of the individual ranks, since each Euler polynomial is nonzero. Each rank is positive, so every block has strictly smaller rank than the original system.

`proper` assumes isobaric data for each factor. Write each datum as a finite family of cuspidal classes using `KPHasIsobaricParameters.iff_blocks`. No family can be empty, since the constant polynomial one has degree zero. Thus the disjoint union of the families has at least two members. Reindex this union by a finite ordinal, carrying the spectral systems along the equivalence. Intersecting the finitely many cofinite conditions and expanding each Euler product gives the required proper cuspidal block product, with repetitions retained.
