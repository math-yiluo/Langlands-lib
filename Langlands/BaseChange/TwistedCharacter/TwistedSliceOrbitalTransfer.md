# Orbital integral transfer on a twisted conjugation slice

In the setting of `TwistedSlicePrincipalAveraging`, let \(V\) be an
invariant open slice with two-point transporter control. For \(y\in V\),
`twistedSlicePoint` is the translated twisted component point represented
by \(1+y\), and `twistedSliceOrbitMap` sends a left coset of its twisted
centralizer to the corresponding conjugate in the saturation.

The theorem `exists_twistedSliceOrbitalTransfer` uses locally compact,
second-countable ambient and fixed unit groups with their Borel spaces.
The ambient units and the slice are totally disconnected, and the slice
is locally compact. The group measures are left Haar, with inversion
invariance on the ambient group. For each
Schwartz–Bruhat test on the saturation it gives a single test on the
fixed algebra. At any slice point, suppose the quotient measures are
compatible with the chosen group and two-sided stabilizer Haar measures,
the ambient stabilizer measure is regular, and the two stabilizer
measures have equal pushforwards to the ambient group. The stabilizers
and their quotient spaces use their Borel structures.
If all fixed-algebra test orbital integrals converge at that point,
the twisted test orbital integral converges and equals the orbital
integral of the descended test at \(y\).

The proof lifts the input test by principal fiber averaging, integrates
the resulting product test over the ambient group in the first
coordinate, and extends the resulting test by zero from the open slice.
`principalOrbitIntegral_eq` transports the integral through the two
quotients using a normalizing function on the ambient group. The same
product test works for all slice points and compatible measures in the
statement. For a closed saturation an ambient test can be restricted
to it by `SchwartzBruhat.restrictClosed`.
