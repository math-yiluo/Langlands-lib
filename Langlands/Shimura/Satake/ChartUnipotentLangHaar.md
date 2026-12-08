# Unipotent Haar measure from height coordinates

`chartUnipotentLangHaar` proves `ChartUnipotentLangHaarStatement c`. The module also
exports `chartAdInv_apply`: inverse conjugation by a chart torus point multiplies the
entry \((i,j)\) at the place \(w\) by the diagonal entry \((i,i)\) of \(t^{-1}\) on
the left and the diagonal entry \((j,j)\) of \(t\) on the right.

The proof takes the Cayley homeomorphism from `chartUnipotentCayleyStatement`, the
height decomposition `chartSkewHeightDecomposition` with its depth estimate, and the
triangular forms of left translation and of the Lang map from
`chartUnipotentTriangular`. It transports the product of additive Haar measures of
the skew height blocks to the unipotent subgroup by the height and Cayley
homeomorphisms. Positivity on open sets and finiteness on compact sets are preserved
by this transport.

In height coordinates, left translation has identity diagonal blocks. If two points
agree at lower heights, the depth estimate makes their translation errors agree at
the current height. `triangularAffineHaar` with all block scales equal to \(1\)
therefore proves left invariance of the transported product measure.

For the Lang map, inverse torus conjugation commutes with the height projections,
since the torus matrices are diagonal. The depth estimate gives the triangular
dependence with diagonal blocks \(X\mapsto X-t^{-1}Xt\), which are the given linear
automorphisms `D d`. The same triangular theorem then supplies a homeomorphism that
agrees with the Lang map. By `map_linearEquiv_addHaar` the pushforward scale of the
block `d` is the inverse of the Haar modulus of the determinant of `D d`. The product
of these scales is the inverse of `chartBlocksModulus c D`, the pushforward scale of
the transported measure.
