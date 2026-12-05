# Uniform Fourier equality on a regular Cartan slice

Fix a regular point \(X\) of a finite-dimensional semisimple algebra
with its module topology over a characteristic-zero nonarchimedean local
field. Give the left quotient by its full unit stabilizer a fixed
right-invariant measure for which the orbital integrals of \(X\)
converge absolutely. Assume Howe's finiteness proposition for invariant
Lie algebra distributions. Use Fourier data consisting of a nontrivial
continuous unitary additive character, a symmetric nondegenerate
bilinear form and regular additive Haar measure.
`CartanOrbitalFourierConstancyStatement` gives a neighborhood of \(X\)
in the centralizer for any specified compact support \(K\) of Fourier
tests. All parameters in the neighborhood are regular, and their
unnormalized orbital Fourier evaluations on tests supported in \(K\) agree with the
base orbital Fourier distribution. In addition, for any Schwartz–Bruhat
test there is a single integrable base orbital majorant for its
pullbacks throughout the neighborhood.

`RegularCartanNeighborhood` supplies a basis of central multiples of
powers of \(X\). By `CartanOrbitalMajorant`, all orbital pullbacks in a
neighborhood are absolutely integrable on the common left quotient.
Right translation proves invariance of their distributions, and the
orbit maps give support in the closure of one compact set's conjugation
saturation after restricting to a compact parameter neighborhood.
`OrbitalPolynomialConstancy` gives eventual equality on each test.
The finite-dimensional restriction argument gives simultaneous equality on Fourier
tests supported in \(K\). Openness of the regular set allows the
neighborhood to consist of regular points.

`SubgroupCartanOrbitalFourierConstancyStatement` assumes right invariance
of the quotient measure under a subgroup \(\Gamma\) and Howe finiteness
for the \(\Gamma\)-invariant distributions supported in the closure of
each compact set's full conjugation saturation. In the proof, right
translation by elements of \(\Gamma\) places the orbital distributions in
this subspace. The finite-dimensional restriction argument then gives
the same simultaneous equality in \(K\). Taking \(\Gamma=A^\times\)
recovers `CartanOrbitalFourierConstancyStatement`.

The local comparison in Harish-Chandra's *Admissible invariant
distributions on reductive \(p\)-adic groups* uses the quotient by the
split component and the locally constant factor \(\lvert\eta\rvert^{1/2}\)
on the regular slice. See §1.1, Lemma 1.2, printed p. 5 (PDF p. 20),
and Corollary 1.3, printed p. 6 (PDF p. 21). This uniformity is used
in the elliptic averaging in §1.6, Lemma 1.19, printed pp. 12–13
(PDF pp. 27–28). The central-power basis argument also gives the
common integrable majorant.
