# Moving a single residue with a separated prefix

Let $k$ start a nonempty suffix of a finite array of slots. The condition
`HasSeparatedPrefix k z` requires $z_i-z_l\ge 2$ for every $i<l$ with
$i<k$. Given an ordered equal-label pair $(j,h)$ with $k\le j<h$,
`suffixFilter L k j h` consists of the other ordered equal-label pairs
whose first slot belongs to the suffix.

This is a refinement of the one-wall deformation in
`GeneralLinearResidualDatumFilteredWall`. It keeps the denominators for
pairs starting in the prefix. Their gaps are controlled throughout the
shift, so the multipliers only have to remove walls within the suffix.

## Real profile

Suppose the prefix is nonempty and the chart has zero-centre offsets
$1/2,-1/2$ at $j,h$ respectively and zero elsewhere. In `suffix_profile`
the heights before centring descend by two in the prefix, then stay at
$1/2$ from $k$ through the slot before $h$, then at $-1/2$. This is
compatible with the doubleton since the two slots receive equal centre
adjustments. The prefix starts high enough for the weighted mean to
move the resulting height of $k$ below zero. Subtracting the mean preserves
all gaps. In particular the height at $k$ exceeds any other by at most one.

## Shift on the residue chart

`IsDominantNumerator.suffix_residue_segment` starts on an isolated ordered
unit wall whose profile has a separated prefix. It takes any weakly ordered
endpoint with the same separation on the given chart. On the segment the
uncancelled cofactor is the product over pairs starting in the prefix.
Each factor has real part at least one. Its reciprocal is therefore
holomorphic near the segment of planes and bounded there on the planes by
one. The entire quotient from `wallMultiplier_factor` accounts for the
remaining factors. Multiplying by the dominant numerator gives the regular
family used to move the residue.

`IsDominantNumerator.suffix_wallBound` applies the shift to the real profile
above. For smooth compactly supported height data on a rank-compatible chart,
the filtered entry belongs to `gramWallBound k 1` by `groupedEntry_wallBound`.
This estimates one residue. It makes no assertion about the number of
unit walls met by an exponent.
