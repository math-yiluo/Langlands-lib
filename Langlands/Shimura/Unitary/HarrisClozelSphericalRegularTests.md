# Spherical representations and regular split tests

`SplitMatrixTests` records a pair of Schwartz–Bruhat functions on $\mathrm{GL}_{r+1}(E)$ for a $p$-adic field $E$. The product of points from the respective supports and every point of the convolution support must be regular in the matrix algebra in the sense of `IsRegularCompletionUnit`. The convolution must have nonzero distribution character for the given admissible complex representation, using spherical Haar measure.

## Origin and proof

`splitMatrixTests_nonempty` constructs such a pair when the representation is irreducible with nonzero spherical fixed vectors. By `Jacquet.sphericalBorelJacquet_fixed_nonzero` a smooth representation with a spherical vector has a nonzero vector in the ambient Borel coinvariants fixed by the intersection of the Levi with the level-zero subgroup. The subgroup used in `map_borelJacquetFixed` is contained in that level-zero subgroup. Thus the vector belongs to the image of the integral Jacquet fixed space, which is consequently nontrivial. Apply `exists_regular_split_pair` from `HarrisClozelRegularElementaryTrace`. The identity splitting chart given by the tensor product left unitor in `reducedCharpoly_map_chart_fintype` identifies the reduced characteristic polynomial with the matrix characteristic polynomial.

For two copies of the representation, `SplitMatrixTests.twistedDistribution_ne_zero` evaluates the twisted distribution with the cyclic exchange of the tensor factors. By `cyclicExternalTensorTrace` this equals the ordinary distribution on the convolution and is therefore nonzero.
