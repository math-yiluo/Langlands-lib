# Fourier recovery of a localized smooth distribution

In a real normed space \(E\), let \(T\) be a distribution on an
open domain \(\Omega\), with a smooth cutoff \(\chi\) supported
in a compact set \(K\subseteq\Omega\).
`compactLocalizedDistribution` is the Schwartz functional
\(L(g)=T(\chi g)\).

For the Fourier construction, take \(E\) to be a finite-dimensional
real inner-product space with its Borel structure and canonical
volume. `compactFourierEvaluation` evaluates the localization
against the plane wave with positive phase \(2\pi\langle \xi,x\rangle\).
On a compactly supported spectral test, the localized functional
of its inverse Fourier transform is the integral against this
plane-wave evaluation. The proof commutes the distribution with
integration of a jointly smooth family with fixed compact support.

If the plane-wave evaluation decays to every polynomial order,
all its polynomial moments are integrable. The identity on compact
spectral tests extends by density in Schwartz space, since both
functionals are continuous there. Fourier inversion and symmetry
of the Fourier integral give the classical Fourier transform of
the plane-wave evaluation as the density \(v\) of the localization.
Integrability of every moment makes \(v\) smooth. It represents
\(L\) by the complex-bilinear pairing \(\int_E g(x)v(x)\,dx\) for
every Schwartz test \(g\), using the canonical volume.
