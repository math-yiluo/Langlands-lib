# Tempered presentation for complex even special orthogonal groups

`evenTemperedPresentation` proves `EvenTemperedPresentationStatement` for
\(\mathrm{SO}_{2m+2}(\mathbb C)\), including the torus at \(m=0\). It allows
any Borel measurable structure and Haar measure on the zero group and any
universe for the given Hilbert space.

The proof applies `evenTemperedPresentation_of_irreducible` with
`evenPrincipalSeriesIrreducible`. Indeed, `evenTemperedEmbedding` supplies
\(m+1\) unitary complex characters and an equivariant linear isometry into
the corresponding normalized principal series. Its range is closed by
completeness, invariant by equivariance, and nonzero because the source
is irreducible. Irreducibility of the principal series for these characters
therefore makes the isometry surjective. The resulting linear isometric
equivalence intertwines the group actions, as required by `IsUnitaryEquivalent`.
