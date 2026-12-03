# Transfer of discriminant bounds from a centralizer slice

Let \(F\) be a nonarchimedean local field, represented with its compatible
nontrivial norm, and \(A\) a finite-dimensional normed \(F\)-algebra with its
module topology. Use Borel structures on \(A\), \(A^\times\), and the
centralizer algebra \(B=C_A(S)\) of the chosen \(S\in A\).
In `sliceWeightedDensity` the algebra and its unit group are locally
compact, totally disconnected and second countable. The measures on
\(A\) and \(B\) are additive Haar, and the measure on \(A^\times\) is
unit-group Haar.

Let \(U\subset B\) be clopen with open conjugation saturation. Assume that
\(B\) and the image of \(\operatorname{ad}S\) are complementary, with
\(\operatorname{ad}Y\) injective on the latter for each \(Y\in U\). Suppose
pullback by the volume test pushforward of \(p(g,Y)=gYg^{-1}\) takes an
ambient distribution \(D\) to \(dg\otimes T\). Suppose \(D\) has a measurable
locally integrable density \(\theta\), and the extension of \(T\) to \(B\)
has a locally integrable density bounded on compact sets after
multiplication of its norm by the square root of the absolute discriminant
of \(B\). `SliceWeightedDensityStatement` gives an essential bound on
\(\|\theta\||\eta_A|^{1/2}\) in an ambient open neighborhood of every point
in the saturation. The essential bound is for ambient additive Haar
restricted to that neighborhood.

The proof uses the tensor identity and the volume comparison lemma to
identify \(\theta\circ p\) almost everywhere with the slice density in the
second coordinate. Almost every member of the slice is regular in \(B\) and
therefore in \(A\). The discriminant factorization relates the weights
there by a continuous factor, which is bounded on the slice projection
of a compact clopen product neighborhood. Positivity of the pushed volume
density near the image point transfers the essential bound to the ambient
neighborhood.

This is the passage from a weighted bound on the slice to a local bound
on the ambient Lie algebra in Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, AMS, 1999, Corollaries 6.11 and
6.12, printed p. 41.
