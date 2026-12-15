# Rank-one diagonal of a truncated Eisenstein pairing

`SignedCompactDiagonal` takes a two-by-two array of coefficient functions indexed by the Weyl signs. It assigns the equal-sign entries to the linear and derivative terms of `CompactDiagonal` and the opposite-sign entries to its paired pole.

`TruncationEstimate.diagonal` specializes the off-wall asymptotics of two standard expansions to the pairing `truncatedGram` on the norm-one rational quotient. The minimal parabolic has one simple root, the spectral coordinate pairs to one with its coroot at unit parameter, and the truncation ray is the positive coroot ray. A nonidentity Weyl parameter supplies the second sign. Both enumerations in the conclusion act by the indicated signs on the relative parameter space.

The proof uses `TruncationEstimate.weyl` to put the square estimate in signed form. `StandardExpansion.scattering` recovers the hypotheses of `HasStandardScattering.intervalL2` for both expansions. This gives joint continuity of the truncated pairing on the square for all sufficiently large radii by `IntervalL2.pairing`. Since the path is linear, `weylGram_smooth` gives continuous differentiability for every signed coefficient. `compactDiagonal_of_weyl` now gives the linear, derivative and paired pole terms of `CompactDiagonal` with exponential error on bounded sets of nonzero parameters and cancellation identities at the origin.

The Gram coefficients include the coroot covolume and the indicated induced inner product. This estimate concerns a single pair of families and does not assert uniformity over an infinite basis.
