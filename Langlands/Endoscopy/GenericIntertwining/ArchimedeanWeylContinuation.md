# From shifted formulas to a single Weyl operator family

`WeylLift.continuationOfShifts` specializes the gluing argument of
`Langlands.Analysis.Meromorphic.Exhaustion` to the integral in
`ArchimedeanIntegral`. It assumes a unitary inducing representation, an
invariant quotient measure satisfying `MeasureLaw` with the Borel structure
and finite mass on compacts, opposite representatives, and a `ShiftFormula`
for each strictly positive shift.

For shift \(j\), write \(U_j\) for `shiftedRegion μ j`. The formula consists
of an entire scalar \(d_j\) that is not identically zero and an intertwiner
\(B_j(\nu)\) continuous in the smooth section topology on \(U_j\).
For fixed flat input and fixed target picture, the Hilbert dual coefficients
of this numerator must be holomorphic on \(U_j\). On \(U_0\) we require
\(B_j(\nu)=d_j(\nu)J(\nu)\) for any realization of the integral. Constructing
the positive shift formulas is a separate problem.

The proof supplies \(d_0=1\) and \(B_0=J\) on the interior of the weight
integrability set by the initial convergence, uniqueness, continuity and
holomorphy results. Chamber convergence makes this open set nonempty.
The increasing convex opens from `ArchimedeanWeylShift` therefore form a
connected exhaustion in the sense that each member is connected and their
union is the whole dual.

The resulting `Continuation` has a single open dense `domain`. Its `value`
realizes the integral on \(U_0\) and is smooth-topology continuous as a map
of sections for every parameter, using zero outside the domain. The theorem
`clear` gives \(d_j(\nu)\,\mathrm{value}(\nu)=B_j(\nu)\) throughout the
intersection of the domain with \(U_j\), including zeros of \(d_j\).
Indeed the Hilbert tests separate operators by injectivity of the smooth
embedding and separation by the Hilbert dual. `meromorphic`, `tested_comp`
and `tested_curve` apply scalar gluing to these tests in the full parameter,
under admissible holomorphic pullback and on admissible complex curves.
