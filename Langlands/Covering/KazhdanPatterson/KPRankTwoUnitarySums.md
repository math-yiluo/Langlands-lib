# Stability of unitary constant terms

`UnitaryFunction` combines continuity and rational left invariance with
`UnitaryTerms` for a fixed standard parabolic family. This gives a way to
transport the normalized exponent condition through changes of compact
subgroup and through finite expansions of Eisenstein families.

`UnitaryFunction.right` uses associativity of the group law. Right translation
commutes with the constant term integral and preserves the polynomial orbit
identity for each normalized exponent.

`UnitaryFunction.sum` allows arbitrary complex coefficients on a finite list,
including the empty list. Continuity and rational invariance give integrability
on each unipotent quotient, so `constantTerm_finset_sum` expands the constant
term. Scalar multiplication preserves each exponent by the polynomial orbit
criterion after shifting by the half modulus. The proof indexes the combined
list by the disjoint union of the individual lists via `finSigmaFinEquiv`.
These arguments are elementary consequences of the constant term and
exponent definitions.
