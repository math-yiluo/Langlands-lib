# Compatible quotient measures in the three geometric factors

`RegularGeometricQuotientExistenceStatement p γ` concerns the real norm-one
group, the local group at \(p\), and the prime-to-\(p\) adelic group of the
similitude datum. It assumes second countability of the finite adelic group
and Haar measures on the three groups and on the corresponding ordinary
centralizers. If the transported ambient and centralizer products are both
right invariant, the proposition supplies right invariance of each centralizer
measure and existence of a compatible left quotient measure in each factor.
The quotient measures use the given normalizations.

`regularGeometricQuotientExistence` proves this measure-theoretic consequence
of the continuous group decompositions used in
`HarrisKottwitzOrbitalCompatibility`. It pulls the two right-invariance
hypotheses back through the real and finite decomposition and then through
the local and prime-to-\(p\) decomposition. At each step,
`productRightInvariantFactors` yields right invariance of each factor. For
the centralizers, the proof combines the two pushforwards through the
subgroup product and the centralizer isomorphism by functoriality of measure
pushforward. Each ordinary centralizer is closed. The ambient and centralizer
Haar measures are regular by local compactness and second countability, so
`compatibleMeasureExists` applies at all three places.
