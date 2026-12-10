# Tempered character estimates on individual Cartan chambers

Write \(\Delta(g)\) for `harrisAbsoluteWeylDiscriminant`. The estimates
bound \(\sqrt{\Delta(g)}|\Theta(g)|\) for the regular character of a tempered
representation with the prescribed inverse central character. They use a
commuting exponential family, possibly with a fixed translate that commutes
with its generators, and a common complex diagonalizing basis.

`harrisNormOneEllipticChamberBound` treats open preconnected regular
parameter sets. The diagonal Cartan expansion identifies the weighted
character norm with the norm of a finite exponential polynomial there.
That polynomial is defined and continuous on the whole parameter space,
so its norm has a uniform bound when restricted to a compact parameter
range, even if the compact set meets a wall.

`harrisNormOneSplitChamberBound` treats the product of the positive split
ray with an open preconnected regular phase chamber. The generators span a
Cartan subalgebra and the first coordinate acts by the rank-one boost.
The diagonal entries combine the phase functions with the factors
\(e^t\) and \(e^{-t}\) on the expanding and contracting lines at the
distinguished real place. For phases in a fixed compact range, the bound
has the form \(B(1+t)^N\).

For the split estimate, the proof collects the first-coordinate factors
of the diagonal Cartan expansion. The local comparison of the complex
Vandermonde profile to the translated character has leading
Vandermonde weight \(r+1\) at rank \(r+2\). The translated smooth-test
pairings decay at every positive rate below \(r+1\).
`harrisNormOneTestExponents` then forces the coefficients of positive real
exponents to vanish on the phase chamber. Continuity and compactness bound
the sum of the coefficient norms. The remaining exponential factors have
norm at most one for nonnegative split parameter.

These estimates combine the diagonal radial expansion with the
translated-test argument. This is the Cartan estimate mechanism of
Harish-Chandra, *Discrete Series for Semisimple Lie Groups II*, Theorem 7,
pp. 38–41, here with the explicit rank-one boost and a local comparison by
conjugation.
