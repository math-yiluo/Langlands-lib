# The diagonal action on separated tensors

Fix two block indices \(p,q\) and a linear map \(k:E\otimes H\to F\) from the block coefficients to the ambient one. Assume the real matrix derivative identity in `RealTranslationCoefficientEmbedding`. In particular the ambient derivative there uses the block diagonal part of the real matrix. Let \(c\) be `realDiagonalAttach` for this map. Let \(R_p,R_q\) be the tensor actions on the compact-finite parts of the two inducing blocks tensored with their respective coefficients.

`RealDiagonalAttachActionStatement` gives the following formula for the diagonal tensor action \(G\) of a complex Levi matrix \(X\), with \(X_i\) its component expressed in real pair coordinates and \(d_s\) the normalized trace term.
\[
 G(X)c(a\otimes b)=d_s(X)c(a\otimes b)
    +c(R_p(X_p)a\otimes b)+c(a\otimes R_q(X_q)b).
\]
For distinct indices `realDiagonalAttach_center_left` and `realDiagonalAttach_center_right` consequently identify the action of each trace-corrected central inclusion with the lifted action on its own tensor factor.

The formula follows by extending the assumed identity on real matrices using the complex matrix-unit basis. Each included matrix unit already lies in the diagonal part. The ordinary coordinate identifications from `RealDiagonalTensorAction` and `RealInducedCenterProjection` identify the three derivatives on that basis. Tensor induction then reduces the formula to rearranging the four differentiated factors and the trace term. On a Lie element from one block the other component vanishes and the trace reduces to `realDiagonalBlockScalar`. Holding the other tensor factor fixed gives the hypothesis of `realDiagonalBlockCenter_action`, which yields both central identities.
