# Relative simple roots of a compatible pinning

The adjustment in Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Construction 6.1.18, uses the restrictions of the pinning's simple
roots to the maximal split torus. The definition `QuasiSplitAdjointTorusLattice.simpleRestriction`
transports an absolute simple root to the base-changed centralizer torus and
restricts its character along the centralizer factor of the split inclusion.

The proof first prescribes integer pairings with the absolute simple roots up
to a common positive integer multiple. For Galois-invariant prescriptions it
averages the cocharacter over the Galois group. The resulting sum descends to
the centralizer torus and factors through its largest split subtorus. Its
pairings with the restricted characters acquire a common additional factor
equal to the order of the Galois group.

Prescribing one on all simple roots makes the pairing of each absolute root
proportional to its height. Every relative root lifts to an absolute root, so
the resulting cocharacter is generic. The positive-root decomposition into
successive sums with simple roots shows that every relative simple root is
the restriction of an absolute simple root. Conversely, every simple
restriction has the least positive pairing, so it cannot be a sum of two
positive relative roots.

For arbitrary real values on the distinct simple restrictions, the proof
applies the integer construction to the indicator of each restriction.
After dividing by the positive scales, a real linear combination of these
cocharacters gives the prescribed evaluations.
