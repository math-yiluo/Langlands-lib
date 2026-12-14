# Extending a principal minor by one coordinate

For a basis $b$ and an index predicate $p$, let $P$ project onto the corresponding coordinate subspace. `Langlands.RealReductive.coordinateMinor b p T` is the determinant of $1+(T-1)P$. This is the principal minor on the selected coordinates, written using the ambient space.

`CoordinateMinorStatement K V ι` gives two identities over any field. Suppose $T$ preserves the selected subspace.

* The minor of $ST$ is the product of the minors of $S$ and $T$ for any endomorphism $S$.
* If $i$ is outside the selection and $T b_i-a b_i$ belongs to the selected subspace, adjoining $i$ multiplies the minor by $a$.

This internal determinant calculation compares the positive subspaces on two sides of a root wall, each obtained from a common invariant subspace by adding one root line.
