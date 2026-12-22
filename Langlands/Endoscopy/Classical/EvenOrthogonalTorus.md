# The split torus of paired coordinates in even special orthogonal groups

`EvenOrthogonal.MatrixModel.Frame m d r` records a basis $B$ for the
$(2m+2)$-dimensional space of discriminant $d$, with $r$ pairs of outer
coordinates. It requires the matrix $B^t J B$ to have support only on the
antidiagonal and in the remaining middle square. This condition suffices
for the diagonal action of `OuterDiagonalTorus` to preserve the form.

The two bases in AGIKMS, §§1.1–1.2 and Appendix A.3, give the following
instances for the connected group of Appendix C.1.

* `Frame.binary` uses $B=1$ with $r=m$. The only entries off the
  antidiagonal lie in the binary plane.
* `Frame.wing` takes a square root of $d$ and uses `wingBasis` with
  $r=m+1$. The earlier calculation `wingBasis_transpose_mul_mul` shows
  that the form is antidiagonal in this basis.

On a test scheme, multiply a Gram entry on the two sides by the matching
diagonal entries. For opposite coordinates the two factors are inverses,
and within the middle square both factors are one. Conjugating back by $B$
preserves the original form and leaves the determinant equal to one.
By `matrix_range` this action factors through the closed embedding of the
special orthogonal group. The factor is `Frame.torus`.

The representation `Frame.rep` uses the adapted basis, so the composite
with `Frame.torus` is the outer diagonal action. This gives monicity and
hence a closed split subtorus. `OuterDiagonal.generic` gives genericity of
the descending cocharacter, even if a middle square remains. Given the
bound that the split rank is at most $r$, `Frame.chart` obtains maximality
from `IsSplitSubtorus.isMaximalSplitTorus_of_splitRank_le` and assembles
the rational chart. The rank bound is an explicit hypothesis of this last
construction.
