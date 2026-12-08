# Angles near a unitary torus point with compact centralizer

The inequalities between eigenvalues in distinct reference blocks persist on a
small closed ball of angles. Its image under the circle spectrum map is compact,
so `exists_unitaryCompactDescent` supplies a single test function \(W\) for the
orbital integrals throughout the ball.

The function `unitaryCentralizerAngleIntegral` integrates \(W(h^{-1}t_\theta h)\)
against a fixed measure on the reference centralizer. With a compact
centralizer, a finite measure and a smooth extension of \(W\) to the ambient
matrix space, the compact linear parameter integral theorem applies to the
linear maps given by conjugation by \(h\). Composing with \(t_\theta\) in matrix
coordinates gives a smooth function of the angles.

The Weil formula on the reference centralizer turns this group integral into the
descended orbital integral times the mass of the relative centralizer. That
mass is the original centralizer mass by the transport of measures in compact
descent. This comparison holds for each supplied `OrbitMeasures` at a nearby
angle with the same ambient Haar measure as at the reference point. At that
reference point the integrand is constant with value \(W(z)\),
which compact descent identifies with the given orbital integral. These
identities are collected in `exists_smooth_mass_mul_unitaryOrbital`.
