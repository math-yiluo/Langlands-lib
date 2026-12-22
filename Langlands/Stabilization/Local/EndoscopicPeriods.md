# Elliptic transfer on the imaginary torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.6, pp. 965–966, first treat an elliptic character by its decomposition
as a sum of transfers of stable characters. `EndoscopicSpectrum.EndoscopicPeriodsStatement`
addresses this case. As in `EndoscopicAssembly`, the common height space includes
the heights of both sides, in coordinates based at a common origin.

`RestrictionStatement` treats a coefficient function on this space supported
on the intersection of two lattices. If its restriction to the source has
rapid decay and coroot-rational Fourier series, so does its restriction to the
target. The target lattice must be full and contain a positive multiple of each
source exponent. The Fourier series agree at each imaginary parameter lifted
to the real dual. This compares the two parameter quotients without assuming
that their period groups agree.

For `EllipticStatement`, take `Λ` to be the ordinary lattice of the Levi and
`Γ e` the lattice for the elliptic datum `e`. Take `T` to be an elliptic
character in fixed measure coordinates, and `π e` its stable constituents.
The equality on compact classes is the input from spectral transfer on p. 965.
`Φ` consists of the first maps in height components and `θ` realizes them by
simultaneous transfer. The stable support condition records that these
components are zero outside their respective height lattices. The ordinary
support condition is imposed only on the heights of the orbital indices.
The spectral assumption on the first maps is VIII.3.1(4), with the allowed
rays given in common coordinates.

The conclusion gives zero stable components outside the ordinary lattice,
rapid decay and coroot-rational extension of the assembled coefficients, and
the sum identity (1) of p. 966. Here the support conclusion uses the transfer
equation on all height slices. The argument does not require the uniqueness
of a decomposition of a character. The Fourier series theorem is a premise
for summability in the finite sum over elliptic data. The induced case of
p. 967 is separate.
