# From inverse lifts to Artin weights

`padicArtinWeights` proves `PadicArtinWeightsStatement` for the p-adic determinant computation of AGIKMS v3, Lemma A.6.1. The archimedean computation is separate.

First, `IsBaseReciprocity.units_eq` identifies the bottom-field reciprocity value with its image under the canonical field equivalence. This equivalence preserves $-1$, which is its own inverse. Next, `spectral_at_neg_one` at exponent one and `CommonClosureSpectral.character_one` give the trivial norm value. By `geometricNorm_spec` the positive square root is one, so the norm diagonal is trivial, also at the inverse lift.

For the triangularization, the coordinate bijection identifies the dimension with the cardinality of the label set. Pull back the dual action using `ClassicalReflection.factorCoords` for the change of basis $C$. For each coordinate vector $e_i$ we have
$$
C U e_i = \phi(w^{-1},1) C e_i.
$$
Thus `factorCoords_weil` evaluates the image of the $j$-th dual coordinate on $e_i$ as $U_{ji}$. The resulting matrix is lower triangular. Reverse the order of both the dual basis and its labels by `Fin.revPerm` to obtain an upper triangular matrix with the required diagonal.
