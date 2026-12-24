# A product formula for the local character expansion

`TensorGermStatement` supplies the character expansion on the two-factor
group used for transfer in AGIKMS, arXiv:2410.13504v3, Appendix D.3
(pp. 183–184). The formula follows from the external tensor product trace
and the Fourier transform on an orthogonal direct sum.

Fix two `GermModel`s over the same nonarchimedean local field of
characteristic zero and the same unitary additive character. Use the two
specified group measures and the corresponding character families. Each
group is locally compact, Hausdorff, totally disconnected and second
countable. Assume admissibility and irreducibility for the external tensor
products that form `tensorFamily`.

`tensorGermData` pairs every term of the first germ with every term of the
second. The distribution of a pair is the tensor of its distributions, its
coefficient is the product of its coefficients and its dimension is the
sum of its dimensions. The top dimension is $d_1+d_2$. Its regular terms
are indexed by pairs of regular indices. The remaining three kinds of
pairs all have smaller dimension.

The resulting expansion holds at the identity for `tensorFamily` in the
product of the two given charts. It uses the product group measure,
the orthogonal sum of the bilinear forms and the product additive Haar
measure. The latter is exhibited as a regular additive Haar measure.
Every term has the asserted homogeneity for square dilation. The result
concerns distributions and their coefficients, with no identification of
product stabilizer measures required.
