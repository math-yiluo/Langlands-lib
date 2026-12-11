# Joint archimedean absolute convergence

`KPArchimedeanJointConvergenceStatement` concerns a continuous kernel evaluated
on purely archimedean arguments. At each infinite place the projected argument
is a local inversion-coordinate argument with a fixed right multiplier.
The Weyl elements may vary by place. If the function has a spherical bound
with strictly decreasing exponents \(l_i\), the joint kernel is integrable
for the product of the real and complex additive Haar measures.

The global spherical weight factors over the infinite places, with exponent
\(l+\rho\) at real places and \(2(l+\rho)\) at complex places. The factor of two
is the real dimension of the complex field. The local positive spherical
integral is finite at those exponents because the half sum of roots accounts
for the inversion-root inequality. The proof multiplies the integrable local
weights and uses the resulting product to dominate the joint kernel.

`kpPowerCenterInduced_archimedeanSphericalBound` supplies the bound for a
power-center induced section with the stated Eisenstein character and real
exponent. It specializes the star-section bound to the power-center subgroup
and to arguments integral at every finite place.
