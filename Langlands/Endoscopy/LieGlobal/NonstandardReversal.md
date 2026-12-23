# Reversal of the nonstandard kernel comparison

`NonstandardReversalStatement` asks for the inverse orientation of a
nonstandard triple, both for `LeviTriple` with possible central directions
and for the simply connected `Triple`. It is derived from the root and
coroot scaling conditions (1), Galois equivariance (2), and the regular
stable correspondence in J.-L. Waldspurger, *L’endoscopie tordue n’est pas
si tordue, intégrales orbitales* (15 May 2006), §1.7, pp. 13–14. The
measure convention is that of §3.10, p. 39. The kernel formulation and the
version allowing central directions are internal extensions.

For an ordered pair of triples `T` and `U`, `Reverses T U` requires both
rational linear maps to be inverted and the root bijection to be reversed.
At a root of the original first group the new scale is the reciprocal of
the old scale at the corresponding root of the second group. On the full
torus Lie spaces the two linear maps must be inverse. On regular rational
Lie elements the two correspondence relations must be transposes.

For every pair of kernels with a common additive character the predicate
also requires two equivalences. Exchanging the groups and kernels preserves
`NonstandardCompatible`, including the exponential transport of centralizer
measures. Independently, it preserves `NonstandardComparison`, including
existence of finite transversals and the equality for every allowed choice
of representatives. The second equivalence alone does not assert either
kernel identity.
