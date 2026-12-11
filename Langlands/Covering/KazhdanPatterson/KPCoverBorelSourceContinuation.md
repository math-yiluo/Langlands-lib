# Continuation from a conjugate Borel source

`kpCoverBorelSourceContinuation` derives the root hyperplane continuation for a
split torus Levi source from continuation for all inducing characters at the
standard Borel, with the same Iwasawa compact. The standard domains are
complements of level-uniform exceptional sets for the scaled positive
diagonal differences.

Rational Borel conjugacy gives an isomorphism of source parabolics.
Restriction along this isomorphism transports parameters, and
`kpCoverBorelSingularDomain` identifies the inverse image of the standard
domain with a root hyperplane family complement for the given presentation.
The positive multiples in `kpCoverBorelRootComparison` bound the required
standard chamber threshold by a threshold for the original source.

Rational left translation takes a section to the conjugate inducing
character and preserves compact finiteness. The Weyl representative is
multiplied on the right by the inverse of the source conjugating point, so
the target inducing character stays the same. The source operator
comparison gives a scalar height power. Multiplying the pulled-back
continuation by its inverse, the exponential of a complex linear form,
recovers the original intertwining operator in the regular chamber and
preserves the smooth target sections throughout the domain.
