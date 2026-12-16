# Matching every outside word on a fixed pair of tensors

For a finite set $S_0$ of finite places, `MatchingAt` records the conditions
on the original tensors needed to insert spherical tests away from $S_0$.
A finite set $R$ of places specifies the local tests. Its finite places are
in $S_0$, and the factors off $R$ are the scaled units of `TameOutside`.
`LocalMatching` requires the finite matches on $R$, the infinite matches,
a factor excluding exceptional powers and an elliptic support condition on
both original tests at one place. `MatchingAt` requires that both the
exceptional-zero and elliptic witnesses can be taken in $S_0$.

`RealizesTensor.matchingWords` assumes this condition, a tensor realization
with central Haar measures, rank at least two and the full tame spherical
orbital identity `KPSphericalOrbitalTransferStatement`. For arbitrary local
Haar measures on the outside covers and any choice of uniformizers, every
ordered insertion then satisfies `MatchingFactors`.

Indeed, the realization identifies the character restrictions needed by
`TameOutside.sphericalPair`. At each outside place `tameWordMatch` gives
orbital matching of the insertions on that pair of averaged units. The
functions used in both word operators agree with the corner functions for
the same standard elements and adjoint flags. The local coordinate map is
continuous by the homeomorphism for the tame splitting. Finally
`matchingFactors_of_wordMatch` assembles the local calculations and keeps
the two witnesses unchanged. This is a reduction of matching for the word
operators used in spectral isolation to matching on the original tensors
and the separate spherical orbital identity.
