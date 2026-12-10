# Trace-normalized mass in a positive angle chamber

`unitaryLiePositiveChamberMass_eq_compactRootDerivative` evaluates the
point-mass coefficient for a chamber with a sign-aligned angle. Write
\(r\) for the number of positive cross roots, \(d\) for the number of all
positive roots, \(M_K\) for the trace-one compact mass and \(c\) for the
trace density scale. If \(C\) is the compact-root product and \(D_C\)
is its differential operator, the coefficient is
\(c(-2\pi)^r M_K\,\mathrm{i}^d D_C C(0)\).
`unitaryLiePositiveChamberTraceMass` is the coefficient at \(c=1\).

Choose a smooth compactly supported scalar test equal to one at zero
and extend its cone trace pullback to an ambient test of compact
support. On the open sign-aligned cone the weighted orbital integral
equals the compact-root product times the orthant profile of the scalar
test and the constant \(c\pi^r M_K\,\mathrm{i}^d\).
The collision derivatives agree there by locality. Positive multiples
of a sign-aligned angle stay in the same chamber and cone, so the
chamber coefficient is the collision derivative at zero of the smooth
profile expression. The differential pairing contributes \(2^r D_C
C(0)\), and \(r\) profile derivatives recover the scalar test with sign
\((-1)^r\).
