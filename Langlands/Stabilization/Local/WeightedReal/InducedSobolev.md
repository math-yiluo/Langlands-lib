# Compact Sobolev bounds in a common induction picture

`InducedSobolevStatement` is a derived step for the uniform spectral bounds
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, V.1.2, pp. 470–471. It allows one to check the finite-vector
hypothesis of `WeightedDecayStatement` in a single representation when using
the compact Casimir.

For a parabolic pair of a real reductive group, take a unitary admissible
representation of the zero Levi whose Harish-Chandra module has finite
length. Let \(\pi\) be normalized induction at zero. Write \(\rho_\nu\)
for normalized induction at the complex exponent \(\nu\) transported to
the Hilbert space of \(\pi\) by `commonInduction`.

All \(\rho_\nu\) are admissible. A single natural number \(C\) bounds the
multiplicity of every irreducible compact type of dimension \(d\) by
\(Cd\), for the inducing representation and for every \(\rho_\nu\), using
the respective maximal compact subgroups. For imaginary \(\nu\) the
representation \(\rho_\nu\) is unitary.

For any adapted basis \(Y\) with signs \(s\) as in `CompactCasimirStatement`,
put \(z=1-\sum_a ((1-s_a)/2)(1\otimes Y_a)^2\). Fix a linear weight \(W\)
on a subspace \(D\) of the common Hilbert space, a natural number \(n\) and
a real number \(M\). The condition

\[
 v\in D,\qquad \|Wv\|\le M\,\|d\rho_\nu(z^n)v\|
\]

for every smooth compact-finite vector \(v\) of \(\rho_\nu\) is equivalent
to the same condition for \(\pi\). Here the differentials denote the
enveloping actions on smooth vectors. This equivalence holds for every
complex exponent. It uses only compact directions in the differential.
The weight, domain and constant are fixed in each comparison and can be
chosen anew at each exponent. The assertion leaves the size of the weight
to a separate estimate.
