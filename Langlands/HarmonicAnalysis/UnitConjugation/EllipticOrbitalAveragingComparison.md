# Comparison of an elliptic Fourier orbital distribution with a smooth average

Fix a regular elliptic point \(X\) of a finite-dimensional semisimple
algebra over a characteristic-zero nonarchimedean local field. Fix the
invariant pairing and additive character, the additive Haar measure,
and compatible Haar and orbital quotient measures for which the
orbital integrals of \(X\) converge absolutely. Given Howe finiteness,
`EllipticOrbitalAveragingComparisonStatement` chooses Haar measure on
the quotient of the unit group by its center. On tests supported in
any specified compact set, a conjugation average of the Fourier
transform of one test agrees with the Fourier orbital distribution
times a positive scalar. The averaging test is supported on the
conjugation saturation of the regular elliptic slice points at \(X\).

The elliptic stabilizer is compact modulo the center, so the central
quotient Haar measure can be normalized to project to the orbital
measure. Howe finiteness provides a single neighborhood in the
centralizer where the Fourier orbital evaluations agree for the given
test support. The conjugation slice pushes the product of two restricted
additive Haar measures to a positive multiple of Haar on a compact
open set. The averaging test is that multiple of the indicator of the
set. Inserting it turns the integral over the ambient algebra into
integration over the two slice coordinates.

Symmetry and invariance transpose the Fourier pairing and invert the
conjugating class. The unit coordinate of the slice is absorbed by a
left translation on the central quotient. The Cartan orbital majorant
ensures absolute integrability for this change of variables and Bochner
Fubini. With the conjugating class integrated first, the Cartan
coordinate contributes the common Fourier orbital evaluation. The
positive scalar is the product Haar mass of the two slice balls.

`SubgroupEllipticOrbitalAveragingComparisonStatement` uses an open normal
subgroup \(\Gamma\) and its Howe finiteness bound. The weight on the
central quotient is the indicator of the inverse image of the orbital
cell \(C_{A^\times}(X)\Gamma\) in the left coset space. It is continuous
and invariant under left and right shifts by \(\Gamma\). The Cartan
constancy argument uses the orbital measure restricted to this cell.
The slice can be chosen with its unit coordinates in \(\Gamma\), so
absorbing them by left translation preserves the weight. The resulting
comparison identifies the weighted average with the Fourier transform
of `subgroupOrbitalDistribution` on the given compact test support.

This is the comparison in Harish-Chandra's *Admissible invariant
distributions on reductive \(p\)-adic groups*, §1.6, Lemma 1.19, printed
pp. 12–13. It connects local summability of the Fourier average to the
elliptic case of Theorem 1.1.
