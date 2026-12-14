# Reproducing covered traces by tests over regular powers

`kpRegularPowerLocus` consists of points of a cover whose projections are
regular semisimple and are actual $n$th powers. For a Steinberg cover with
the specified Hilbert pairing or inverse pairing and defect hypotheses,
`exists_kpFreePowerTest` reproduces the traces of any covered test by one
supported on this locus. The family of representations must be finite,
irreducible, admissible and genuine for the same coefficient character, with
the same action of the full centre. No ordinary lifts are required.

This is a local interpolation result for places where the test is free in the
trace comparison. Consider the subspace of trace vectors obtained from tests
supported on the indicated locus. A linear functional vanishing on that
subspace kills the vector of character values at every interior point by
uniqueness of local values. At a regular point which is not good, every genuine
character vanishes. At a good regular point, `kpGoodRegularSupport` expresses
the projection as a central translate of a regular power. Taking a corrected
star lift of the root introduces at most a further kernel factor. Translation
by both factors multiplies all character values by a common scalar. Openness
of the corrected star map at this root places the star lift in the interior.
Thus the functional kills the character vector almost everywhere, since the
regular set has full measure.

By `kpCharacterLocalIntegrability`, the trace vector is the integral of the
character vector times the test. Local integrability and compact support give
integrability in each coordinate. Moving the continuous linear functional
through the finite-dimensional integral proves that it annihilates this trace
vector as well. Linear separation gives the desired test.
