# Finite split jet systems on the open chamber

Module `Langlands.Representation.RealReductive.ChamberSplitJets`.

The proof of Casselman and Miličić's Theorem 4.1 gives finite generation
for the radial differential operators modulo central equations. The
passage to the first-order system on pp. 886–887 evaluates finitely many
such operators on a spherical function. Here the functions being
differentiated belong to the space of compact translates.

`BoundedSplitMonomial` indexes the commutative monomials in a split basis
of degree at most a given bound. `chamberSplitJet` evaluates the lifted
monomial on a compact translate at the split exponential. The zero
monomial evaluates the translate itself. The directional derivative
along a basis vector increases the corresponding exponent by one.

`exists_eq_sum_chamberSplitJets` expresses any evaluation in the bounded
split-order filtration on a fixed compact translate as a linear
combination of bounded jets on a basis of the translate space. A split
word lifts from a homogeneous polynomial of degree equal to its length,
so its monomial expansion uses only bounded indices. Expanding the
compact endomorphism's value in the basis yields the scalar
coefficients for each filtration generator. The range of the map from
coefficient families to jet combinations is a complex submodule, which
extends the result to the full filtration.

`exists_chamberSplitJetSystem_on` chooses the order bound from
`exists_chamberSplitLift_mem_evaluationFiltration_on`. Raising a jet exponent
either gives another bounded jet or gives a monomial of order one above
the bound. The split-order reduction puts the latter evaluation back
in the bounded filtration. The resulting coefficient functions extend
holomorphically in the simple-root exponentials wherever the radial
denominators are nonzero. `exists_chamberSplitJetSystem` gives the
unit-polydisc specialization.

Source: Casselman and Miličić, *Asymptotic behavior of matrix coefficients
of admissible representations*, pp. 886–887, following Theorem 4.1.
Literature ID `casselman-milicic-1982-asymptotic-matrix-coefficients`,
SHA-256 `7aa41f2c3e0d1f8c4d1fa4d3b8715e76d07d5b2b37682fa7ee5f73ebde982113`.
