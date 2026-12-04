# The right regular representation of a compact norm-one quotient

For a discrete subgroup Δ of the norm-one Harris group with compact left quotient, `harrisUnitaryQuotientL2` constructs the right regular Hilbert representation and the faithful embedding of the smooth quotient functions. The measure is compatible with ambient Haar measure and subgroup counting measure in the sense of `IsCompatible`. The theorem `harrisUnitaryQuotientL2_isCompatible` supplies this compatibility for the compact quotient Hilbert decomposition.

The norm-one group is a closed subgroup of the units in a finite-dimensional real matrix algebra. The Library proves right invariance of ambient Haar measure from compactness of the discrete quotient. Subgroup counting measure is two-sided Haar by discreteness. The Library's compatible-measure existence theorem then gives the regular right-invariant quotient measure and the complex Weil formula. Compactness gives finite mass, and right invariance and nonzero mass give full support. This is the quotient measure used for the right regular representation in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, Chapter VII, §5.1.

Pullback along positive right translation gives unitary operators on the quotient `Lp` space. Joint continuity on the quotient gives continuity of their `Lp` orbits. The exponential charts imply continuity of every smooth quotient function. On the compact quotient these functions lie in `L²`, and full support identifies their pointwise values from their almost-everywhere classes. The same pullback formula defines both right actions, so the embedding intertwines them.

The theorem `harrisUnitaryQuotientL2_discreteDecomposition` applies `compactQuotientDiscreteDecomposition` to this action. It gives the Hilbert sum of closed irreducible invariant subspaces on the same quotient measure.

Continuity of each smooth function on the left quotient follows from `continuous_harrisUnitarySmoothQuotient`. [Smooth functions and real right derivatives](HarrisUnitaryRealQuotientDifferential.md)
