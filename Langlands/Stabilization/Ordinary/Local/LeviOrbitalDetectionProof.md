# Proof of detection for a rational Levi

For each component, factor the inclusion as a rational Levi in a
parabolic followed by the parabolic inclusion. Apply
`DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` using
`parabolicDynamic` and `dynamicGeometricUnipotentRadical`. The range of
the composite equals the dynamic centralizer of the resulting cocharacter.
The composite is a closed subgroup inclusion and hence a monomorphism,
so it represents this centralizer.

With these cocharacters, `leviCentralApproach` gives arbitrarily small
central shifts into the ambient strongly regular locus while keeping the
parameter in a prescribed neighborhood. Convergence gives continuity
of the translated integrals by `orbitalShiftContinuity`. The first part of
`centralOrbitalDetection` now applies with the given coherence hypothesis.
It yields both the invariant and the stable assertions, including the
quantifier over choices of representatives.
