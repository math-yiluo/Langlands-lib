# Proof of principal matching

`principalMatching` works outside the initial set. Given a matrix over
Frobenius, `principalSection` sends an integer to that power of the lift in
the L-group. This homomorphism is continuous on the discrete Weil quotient
and projects to the identity. `principalDatum` uses the entire L-group, the
identity matrix and trivial cocycle. Connectedness of the dual group gives
the required identity component because every matrix centralizes one.

The embedding is the identity. Two Frobenius classes related by it have
representatives with identical matrix entries, and every class is related
to itself by any representative. Pull back a double coset to the singleton
with coefficient one. This gives the Satake identity, and the very same
central extension serves on both sides. Taking the same representative
family on both sides proves that the induced transfer fixes each enlarged
class.

Set the orbital map equal to stable evaluation. A test matches itself at
its original bound. For a matching pair at level $S$, present one basis
multiplier as the spherical list with a single word and coefficient one.
The eigen property of `ExpandsAt` produces its convolution with the target
test at that level. Spherical compatibility preserves equality of stable
evaluations. The original transversal works for the singleton pullback,
which proves the required fundamental lemma at this level.
