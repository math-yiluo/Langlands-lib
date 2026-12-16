# Averaging the Riemann form in a regular period frame

`InitialPolarization.ComplexDegreeStatement` uses a complex abelian scheme
with an initial polarization and an action of a CM field. Suppose an isogeny
of degree $N$ represents $q$ times the CM average of the polarization,
with $q$ positive. Fix the comparison data for finite Weil pairings and a
regular frame for the rational period lattice.

There exist two Riemann forms $\Omega$ and $\Omega'$ on the same lattice.
The normalized form of $\Omega$ gives an away frame for the initial
polarization. The normalized form of $\Omega'$ equals $q$ times the
weighted sum `averageForm` of pullbacks of the first normalized form.
The integral Gram matrix of $\Omega'$ has absolute determinant $N$ in
every integral basis indexed by a finite type in universe zero.

This combines the period realization of complex polarizations, rational
Weil functoriality for the CM action, and the degree formula for a form
computing finite Weil values. The common period frame keeps the two
normalizations compatible.
