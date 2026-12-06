# The weight-zero projection of a rank-one matrix grading

For the Witt grading the matrix coefficient at \(i,j\) has weight \(w_i-w_j\), which belongs to \(\{-2,-1,0,1,2\}\). The polynomial \((T^2-1)(T^2-4)/4\) equals one at weight zero and vanishes at the other weights. `zeroWeightProjector_coordinate` computes its effect on a coordinate with a specified weight. `zeroWeightProjector_commute` shows that it commutes with every real linear map commuting with the weight operator.

On matrices, `leviMatrixProjection` keeps entries at \(i,j\) with \(w_i=w_j\). For two matrices supported in nonnegative weights, a summand of their product in such an entry can be nonzero only if the intermediate coordinate has the same weight. This gives multiplicativity in `RankOneMatrixLeviProjectionStatement`.
