# The embedding coordinates of a Weil point

Let \(L/k\) be finite separable and let \(\Omega/k\) split the minimal
polynomial of every element of \(L\). For an affine group scheme \(T\)
locally of finite type over \(L\), put \(W=\operatorname{Res}_{L/k}T\).
The embedding product isomorphism over \(\Omega\) has one factor
\(T\otimes_{L,\tau}\Omega\) for each \(k\)-embedding
\(\tau:L\to\Omega\).

`SplitWeilDepth.embedding_projection_extend` identifies the \(\tau\)-coordinate
of an extended point \(y\in W(k)\) with the extension along \(\tau\) of its
image in \(T(L)\) under `weilRationalPointsEquiv`. This gives the individual
points needed to test character congruences on the product.

The proof derives this formula from the coordinate morphism identity
`AffineWeil.embeddingProductIsoOfBijective_hom_π`, using the separable tensor
decomposition `Langlands.Algebra.SeparableTensor.embeddingEvaluationStatement`.
The coordinate morphism first compares direct with iterated base change,
then applies the base change of the evaluation \(W_L\to T\).
Functoriality on rational points and `towerBaseChangeIso_inv_rationalExtend`
identify the first image with the successive extensions of \(y\).
Naturality (`rationalExtend_map`) moves evaluation before the last extension.
Finally `weilEvaluation_rationalExtend` identifies the resulting \(L\)-point.
