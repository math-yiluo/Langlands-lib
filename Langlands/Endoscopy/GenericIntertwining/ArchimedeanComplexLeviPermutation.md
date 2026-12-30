# Levi parameter changes for complex general linear blocks

This module treats the complex symplectic and special orthogonal Levis
and the real quasi-split unitary Levis. A width-preserving bijection
of the general linear blocks relates the two charts. The residual ranks
are equal. In each target block we allow field conjugation, the inverse
transpose, both, or neither, followed by an imaginary determinant twist.
The maps `ComplexClassical.permuteBC`, `ComplexClassical.permuteEven`
and `RealLevi.permuteUnitary` implement these operations on Hilbert
representations, keeping the residual action fixed up to the rank
identification.

The three `IsBCLeviParameter.permute`, `IsEvenLeviParameter.permute`
and `IsUnitaryLeviParameter.permute` results start from a parameter
assigned to the source representation. They give a bounded parameter
assigned to the changed representation and exhibit the two assemblies
using the same residual parameter up to `rankParameter`. Over the complex
field the conclusions also give continuity of the labelled homomorphism.
For the unitary group the assembly is on the real Weil group.

`ComplexClassical.permuteCharacters` first moves the lists of characters
along the given bijection. Then `signedCharacters` precomposes with
complex conjugation when selected, applies the prescribed duality and
shifts the exponents by the imaginary twist. The resulting matrix on
$\mathbb C^\times$ is described by `glParameter_signedCharacters` up to
simultaneous conjugation in each block.

The comparison follows from the Levi factor and parameter descriptions
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §§1.7 and 2.5. In each proof `residual_rank_change`
transports the residual representation together with its temperedness
and parameter relation. `IsHilbertBlockModel.permuteComplex` produces
the changed Hilbert factors and their character lists. Inserting them
in `bcLeviWeil`, `evenLeviWeil` or `realUnitaryAssembly` gives the
required equality and the corresponding assignment gives the bounds.
These are changes in product coordinates. The signs need not arise
from one element of the ambient Weyl group.
