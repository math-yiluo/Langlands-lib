# The orbital derivative limit at definite collision blocks

The diagonal torus in the compact form is the centralizer of any regular
compact-form torus point. Transporting its Haar measure with its exponential
box density across this equality gives the regular centralizer measure.
The compatible quotient measure exists for the two-sided Haar measures on
the compact group and its centralizer. The regular mass formula thus
computes the torus mass from its trace density.

At a reference point with definite collision blocks, the reference
centralizer is compact. `exists_smooth_mass_mul_unitaryOrbital` gives a smooth
function whose value near the reference point equals the orbital integral
times the mass of its supplied centralizer measure. Divide this function by
the common regular centralizer mass and multiply by the Vandermonde. A
smooth cutoff supported in the neighborhood of that identity interpolates
between this local expression and the global regular normalization in
`unitaryOrbitalWithCutoff`. Both expressions have the required quotient
value at every regular angle in the support of the cutoff.

The cutoff is one near the reference point, so the derivatives there are
the derivatives of the smooth local expression. The collision Leibniz
formula concentrates the derivative on the Vandermonde at the reference
point. The mass-weighted value there uses the original centralizer mass,
which equals the compact-form centralizer mass. The noncompact collision
count is zero and the Weyl ratio is one. Continuity of the iterated
derivatives gives the limit through regular angles with the prescribed
compact-form volume ratio.
