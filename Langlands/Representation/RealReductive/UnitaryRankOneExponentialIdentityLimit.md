# The group orbital derivative at the identity of \(U(1,1)\)

`unitaryOrbitalDerivativeLimit_rankOne_at_zero` gives the group orbital
derivative limit for one unitary factor of signature \((1,1)\) at zero torus
angles. It yields the smooth normalized orbital function on the regular
locus and the limit in the collision direction there.

Let \(Q\) be the total quotient mass at the identity. Inclusion of the
identity centralizer, followed by rescaling its measure by \(c^{-1}\), gives
an ambient Haar measure \(\eta_1\) of trace density one, defined by
`OrbitMeasures.identityTraceOneMeasure`. The Weil formula
identifies the original ambient measure with \(Qc\,\eta_1\). The regular
torus mass is \(c(2\pi)^2\), so the normalized weighted Lie integral for a
test \(F\) equals \(Q/(2\pi)^2\) times the raw weighted Lie integral with
measure \(\eta_1\). The same scalar relates their derivatives on the regular
locus. Uniform Lie derivative bounds give the required lower derivative
bounds, and `tendsto_unitaryRankOneCollisionLimit` gives the scaled top
derivative limit \(-2\pi i Q F(0)\).

The compact form centralizer at zero is \(U(2)\), with mass
\(c(2\pi)^3\). Dividing by the compact torus mass gives
`CompactFormMeasures.volume_rankOne_zero`. There is one noncompact collision
root, the Weyl stabilizer ratio is \(1/2\), and the linear Vandermonde
derivative is \(2i\). Their product with the compact quotient volume and
\(Q F(0)\) agrees with the scaled Lie limit. The group formula follows from
`unitaryOrbitalDerivativeLimit_at_zero_of_unitaryLieOrbitalIdentityLimit`.
