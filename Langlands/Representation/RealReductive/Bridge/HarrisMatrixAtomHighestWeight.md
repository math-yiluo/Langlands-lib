# Highest weights of compact-complement atoms

`IsHarrisMatrixAtomHighestWeight` is the system of diagonal and positive
matrix-unit equations on a vector of compact-complement coordinates. The
positive units in the original indices are \(E_{pq}\) with \(q<p\). Reversing
both indices puts them in upper triangular order. The orthonormal basis used
in `harrisMatrixAtomDifferential` transports these equations to the Lie
action on the atom.

Let the set of places be finite, and let the compact-complement atom be
finite-dimensional and contained in the compact-finite space of a
`HarrisMatrixRealRepresentation`. The atom is irreducible for the product
of complex general linear Lie algebras by
`isIrreducibleLie_harrisMatrixComplement`. The product highest weight
existence theorem gives a nonzero highest weight vector in reversed
coordinates. The diagonal grading with entries \(-p\) in those coordinates
has a one-dimensional extremal eigenspace by
`productDiagonalGrading_eigenspaces`. Every vector of the same highest
weight lies in that eigenspace. Transport back to the original coordinates
gives `exists_harrisMatrixAtomHighestWeight_line`.

Suppose a finite-dimensional coefficient action has the same scalar
infinitesimal character as the ambient action and the coefficient highest
weight is taken for a grading that is strictly increasing at each compact
place. The atom and the coefficient share their scalar infinitesimal
character at each such place by `HarrisMatrixComplementInfinitesimalStatement`.
The upper Verma character formula identifies the shifted weights up to
permutation. The \(\mathfrak{sl}_2\) relations on each pair of indices give
nonnegative integral differences in upper triangular order, so the real
parts after the \(\rho\) shift strictly decrease. This fixes the
permutation. Reversing back gives
`harrisMatrixAtomHighestWeight_eq_coefficient`.
