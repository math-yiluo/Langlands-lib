# Compact representatives at the zero frame level

`HasCompactZeroRepresentatives` says that one compact set meets every left orbit of the rational subgroup in the adelic stabilizer at level zero. `hasCompactZeroRepresentatives` proves it for a finite-dimensional rational division algebra with unit frame coefficient $a$.

The representative is the middle vector. Apply `exists_frameLineData` to the inverse isometries at the real and finite components. The proof bounds the line entry $u$ and the entries $p,q$ of the third column in three steps. Each uses `exists_rational_frame_translate` to realize the change of coordinates as a left translate in the stabilizer.

1. Use `hasCompactLineReduction` and extend a common rational line isometry by the identity. This puts $u$ in fixed compact sets.
2. Use `compact_radical_first` to choose $x$ with $ux+p$ bounded in both components. Complete $x$ to a triangular isometry by `exists_frameRadical_entry`. Its action replaces $p$ by $ux+p$ and preserves $u$.
3. With the new columns use `compact_radical_middle` to choose a rational skew element $z$ bounding $q+z$. The triangular isometry with parameters $0,z$ leaves both previous entries unchanged.

`compact_frameLine` gives compact bounds on the inverse isometries. Invert the product of the two compact sets and pull it back along the closed inclusion of the stabilizer.

For an involution of the second kind, `hasFiniteFrameStabilizerVolume` combines this compact cover with the nonzero-level dyadic covers to obtain finite stabilizer covolume at every rational level. `IsNormalizedFrameFamily.distinguished_rectangles` applies `exists_orbitMass` and the comparison in `HermitianFrameVolume` to a normalized family. For every Haar measure on the ambient frame group its rational fundamental domain has finite mass, and this mass in real numbers serves as the rectangle mass at both zero and $a$.
