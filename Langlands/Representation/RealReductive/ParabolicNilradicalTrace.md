# The trace of the Levi action on the nilradical

The parabolic half-sum in Knapp, *Representation Theory of Semisimple
Groups* (1986), Proposition 8.22 and (8.34)–(8.36), printed p. 225, is half the
trace on the nilradical. The trace on the split component follows by summing
the restricted root values with their multiplicities.

`leviNilradicalTrace_eq` uses the involution trace form to identify the
adjoint of each restricted Levi operator with the operator for its dagger.
The trace is therefore invariant under dagger. It vanishes on Levi brackets
by cyclicity. After subtracting the split projection, the sum of an element
and its dagger is dagger-fixed and orthogonal to the split component, so
`mem_leviBracket_of_orthogonal` places that sum in the bracket span. This
shows that the trace factors through the split projection.

`two_mul_leviEvaluationShift_zero_eq_trace` transports the real identity to
the Lie algebra model of the nilradical and then extends scalars to
\(\mathbb C\).
