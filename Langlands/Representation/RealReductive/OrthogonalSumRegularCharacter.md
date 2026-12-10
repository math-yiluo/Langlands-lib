# The regular character of a finite orthogonal sum

`HilbertRepresentation.closedInvariantSubmodule` uses the restricted
bounded action on a closed invariant subspace with its inherited
Hilbert norm and topology.

For a finite orthogonal family spanning the whole representation, lift
each integrated operator by projecting to its summand and including the
result. Rectangular trace cyclicity gives the same trace for the lift
as for the operator on the summand. Summing the lifted operators
recovers the integrated action because the orthogonal projections sum
to the identity. Its trace is the sum of the summand traces.

The sum of the regular character functions has continuity on the
regular set and the required integrability by finite addition. Its
integral against a test function is the sum of the summand traces,
which is the trace of the original representation at that test.
