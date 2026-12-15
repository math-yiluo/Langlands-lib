# Continuity of truncated Eisenstein pairings

`truncatedPath` restricts an Eisenstein family to imaginary parameters along a path in real coordinates. It applies Arthur truncation at $rY$ on the norm-one rational quotient. The vector $Y$ is chosen positive on all simple roots in the continuity theorem.

`IntervalL2` requires square integrability and continuity in the $L^2$ seminorm within $[-L,L]$. In `HasStandardScattering.intervalL2`, the path sends this interval into a compact set of coordinates in the domain of holomorphy. The finite Eisenstein expansion of `HasStandardScattering` and `localTruncatedEisensteinFamilyL2Continuity` supply a threshold common to this set. There are only finitely many simple roots, so all their evaluations on $rY$ exceed that threshold for all sufficiently large real $r$. Composing the resulting limits with the coordinate path gives `IntervalL2`.

`IntervalL2.pairing` gives joint continuity of the integral of the first function times the conjugate of the second on the closed square. It tests sequences in the square and uses `tendsto_integral_mul_conj_of_eLpNorm` on the two projected sequences. The integral therefore remains continuous even at points where a separate Weyl quotient formula has vanishing denominators.
