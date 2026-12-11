# Transport of vanishing on Cartan quotients

`cartanOrbitalVanishes_of_conj` transports Haar and quotient measures to
a conjugate Cartan using the group conjugation and its induced maps.
The ambient Haar measure is unchanged by conjugation because it is
left and right invariant. Right translation on the target quotient
changes the conjugation map on representatives from `x ↦ g x g⁻¹`
to `x ↦ g x`. The latter identifies the two orbit integrands for the
same test function. Right translation preserves the compatible quotient
measure.

`orbitalIntegralOn_eq_zero_of_fixedCartan` applies the compatibility
formula for projecting the Cartan quotient to the full centralizer
quotient. The Cartan has finite index in the regular centralizer, so the
fiber quotient has positive finite mass. The projection pushes the
Cartan quotient measure to the supplied centralizer quotient measure
times that mass. The orbit integrand on the Cartan quotient is the
pullback of the centralizer orbit integrand. If the latter is
integrable, its integral vanishes by cancelling the fiber mass. In
the other case the total Bochner integral is zero by definition.
