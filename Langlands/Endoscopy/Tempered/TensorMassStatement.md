# Changing centralizer measures on an ordered row

`Langlands.Endoscopy.Tempered.TensorMassStatement` is an auxiliary
normalization lemma for the regular coefficient comparison in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189. It separates the effect of a constant change of stabilizer
measure from the transfer factor. Such a constant arises when the
measure giving the largest compact open subgroup volume one is compared
locally with a self-dual additive measure. The lemma is algebraic and
allows arbitrary nonzero complex constants.

Use the data of `TensorTests` over a nonarchimedean local field, including
the group measures, charts, matching relation, additive measures,
self-dual bicharacters, three character germs, distinguished index
\(a_0\) and function \(\Delta\). Fix the indexing set and four row
families \(X,S,T,M\), the two codimensions, the distinguished row
\(q_0\) and contracting scalar \(c\). Assume the tensor condition
between \(S,T,M\), the coset volume and character integral conditions
for \(X,M\) with multiplier \(\Delta(a_0)^{-1}\), the dimension
identities, orbital neighborhoods, the two contraction conditions and
the eventual simultaneous ray relations of `TensorTests`.

For nonzero \(b_1,b_2\), suppose the three distinguished rows have
regular slices with functions
\[
   r\longmapsto\frac{\Delta(r)}{b_1b_2},\qquad
   r\longmapsto\frac{1}{b_1},\qquad
   r\longmapsto\frac{1}{b_2}.
\]
Then `TensorTests` holds with \(\Delta,1,1\) and the original matching
relation and Fourier data. Only the distinguished rows have slice
hypotheses. No claim is made here that particular stabilizer measures
give these constants or that the source constant is their product.
