# Product of the Weyl representatives of a block permutation and its inverse

Let \(w_\sigma\) be `weylRepresentative B σ` and \(w_{\sigma^{-1}}\) the representative of the inverse permutation formed using the reordered block shape. Their product \(w_{\sigma^{-1}}w_\sigma\) is block diagonal. Its block \(i\) is the scalar matrix \((-1)^{e_i}\), where

\[
  e_i=\sum_{\substack{j>i\\\sigma j<\sigma i}} N_j
       +\sum_{\substack{j<i\\\sigma i<\sigma j}} N_j.
\]

The calculation starts from the signed coordinate permutation `titsLift` of `Basic`. The coordinate permutations composing the two representatives are inverse. The entry of the product on a coordinate is the sign from its two inversion counts, one in each numbering. Each block keeps its internal order under the coordinate permutation. The coordinates in blocks that reverse order with block \(i\) contribute their full cardinalities, giving the exponent above.

Suppose \(\pi_i(-1)\) acts by a scalar \(c_i\) on the \(i\)-th inducing block. The scalar diagonal blocks of the Weyl product have determinant norm one. The half modulus and the parameter twists therefore take value one, and on pure tensors the block action is multiplication by \(\prod_i c_i^{e_i}\). Tensor extensionality gives this action on all vectors. Regrouping the product by inversions yields `inducedEval_weylProduct_mul`,

\[
  f(w_{\sigma^{-1}}w_\sigma k)
  =\left(\prod_{(i,j)\in\operatorname{inv}(\sigma)}
      c_i^{N_j}c_j^{N_i}\right)f(k).
\]

This is a calculation with the signed representatives in `Basic` and the covariance of parabolic induction. The scalar is the translation factor needed in the adjoint identity for the normalization.
