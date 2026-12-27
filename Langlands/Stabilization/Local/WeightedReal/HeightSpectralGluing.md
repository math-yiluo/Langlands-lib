# Recovering a height profile from spectral cutoffs

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, pp. 470–473, the cutoff enters first through
convolution in the imaginary parameter. Fourier inversion in (4) on
p. 472 converts it into multiplication by a function of height.
The ensuing symmetry in two cutoffs is what allows gluing on p. 473.
`HeightSpectralGluingStatement` isolates this argument for Schwartz
spectra on a unitary axis. It also gives a converse and a closedness
assertion for the spectral families.

Let \(A,B\) be finite-dimensional real inner product spaces with their
Borel structures and self-dual volumes. Let \(p:A\to B\) and \(i:B\to A\)
be real linear maps such that \(\langle it,X\rangle=\langle t,pX\rangle\).
This includes the height projection and the dual inclusion in the
convolution on p. 471. The identity maps give the setting of (4).
In coordinates the imaginary parameter is \(2\pi\mathrm i\,t\).
Write \(\mathcal F J=\texttt{heightCoefficient}\,J\) for the transform
with negative sign and \(\widehat b=\texttt{heightHat}\,b\) for the
transform with positive sign.

For \(b\in C_c^\infty(B,\mathbb C)\), `heightSpectralAction` is the
continuous linear Fourier multiplier with symbol \(b\circ p\).
The first assertion identifies its value on \(J\in\mathcal S(A,\mathbb C)\)
and its height coefficient by
\[
 T_b J(u)=\int_B J(u+it)\widehat b(-t)\,dt,\qquad
 \mathcal F(T_b J)(X)=b(pX)\mathcal F J(X).
\]
Here \(it\) denotes the image of \(t\) under the map \(i\).

For a family \(\Phi=(\Phi_b)_b\) of such Schwartz functions,
`compatibleSpectra` requires \(T_c\Phi_b=T_b\Phi_c\) for all \(b,c\),
expressed using the convolution integrals. The compatible families form
a closed subset of the product of Schwartz spaces. Compatibility is
equivalent to the existence of a unique smooth function \(F:A\to\mathbb C\)
such that
\[
 \mathcal F\Phi_b(X)=b(pX)F(X)
\]
for every \(b,X\). The products in this formula are Schwartz. There is no
additional global growth condition on \(F\). The statement treats the
Fourier step alone. Realizing the spectra by invariant tests and identifying
the resulting profile with a weighted character are separate questions.
