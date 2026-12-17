# Weighted coordinates from a graded centralizer basis

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.2, uses the Kostant section (1.2.2) on p. 9 to obtain homogeneous coordinates on p. 10. The argument here uses the bases of the graded pieces chosen in `Langlands.Ngo.KostantCoordinates`. It works over every commutative test algebra over the given field.

`kostantCoordinates` proves `KostantCoordinatesStatement`. The theorem `principalBorelDecomposition` supplies the decomposition of the principal centralizer into nonnegative grades and its dimension. The existence part of `kostantSection` gives an inverse to the restriction of the characteristic map to the slice.

## Degrees and dimensions

Write \(V_j\) for the intersection of the principal centralizer with principal grade \(j\). In `pieces`, the join over all nonnegative degrees reduces to the finite join indexed by `KostantDegree p`. An omitted degree is positive, so it has no toral part. A root of that height would contradict the upper bound on height plus one in the definition of `coxeterBound`. The index set retains zero even when there are no roots.

Distinct indices give distinct integer degrees. Independence of the principal grades therefore gives independence of the \(V_j\). In `rank_sum`, `finrank_biSup_eq_sum` computes the dimension of their join as the sum of the `kostantRank p j`. The dimension formula for the centralizer identifies this sum with the rank of the character lattice.

## Coordinates over a test algebra

Index the combined family of vectors by pairs \((j,i)\), where \(i\) indexes `kostantBasis p j`. Each vector belongs to the centralizer, and the basis expansion in each \(V_j\) shows that the family spans the centralizer. Its cardinality is the sum just computed, so it is linearly independent over the field.

For a test algebra \(A\), `independent` extends the family over the field to a basis of the ambient Lie algebra. `Lie.kernelBaseChangeBasis` carries this basis to a basis over \(A\). The images of the original vectors are an injectively indexed subfamily, hence are linearly independent over \(A\).

`vector_sum` rewrites `kostantVector` as the translate by the image of `principalMinus p` of a single sum over pairs. Cancelling that translation and applying linear independence recovers each coefficient. Conversely, after subtracting the translation, the definition of the slice puts a point in the \(A\)-span of the images of the centralizer. `Lie.lieKernelMapLinear_mem_span_image` puts every such generator in the span of the combined family over \(A\). Expressing the difference as a finite sum gives the required tuple. These two arguments prove `slice_bijective`.

Finally, `coordinates_of_slice` identifies `kostantPoint` with the composite of this parametrization and `IsKostantSection.sliceEquiv` on \(A\)-points. The composite is bijective. `kostantPoint_dilate` from `Langlands.Ngo.KostantCoordinateDilation` gives the dilation formula with weight \(j+1\) on the coordinates from \(V_j\).
