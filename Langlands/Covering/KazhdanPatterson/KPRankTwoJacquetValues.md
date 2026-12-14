# Jacquet values for the special constituent in rank two

`HasRankTwoTorusValues` requires a genuine smooth representation of the covered diagonal torus to have finite dimension and to agree in trace with a given inducing representation at every distinguished lift of a diagonal power.

`rankTwo_jacquet_values` establishes this property for the normalized Jacquet module of any genuine representation lifting to the ordinary special subrepresentation for the parameters of the given inducing datum. It assumes characteristic zero, the untwisted rank-two Steinberg cover with the specified Hilbert pairing, and that the first parameter is the second multiplied by the absolute value.

The proof uses `exists_kpSteinbergFamily_extending` to retain the given rank-two data inside a family. The ordinary Jacquet module is the external tensor of the two inducing lines by `rankTwo_special_jacquet`. Apply `kpJacquetStarFormula` to singleton blocks, whose scalar powers are always regular. The blockwise star equals the central section by `kpLeviStar_singletons`. The normalized product of line root traces agrees with the trace of the inducing representation by `rankTwoLineRootProduct_eq` and `rankTwo_torus_trace`, since the parameters are trivial on the roots of unity of order dividing the covering degree.

This produces local character values including at the identity. `HasCharacterValue.finite_of_one` therefore gives finite dimension, so uniqueness of local values identifies the character values with traces. This is an internal application of the Jacquet star formula.
