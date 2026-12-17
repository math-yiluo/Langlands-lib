# A compact argument for finite-dimensionality after untwisting

Let $P K=G$ on adelic points. Write $D$ for a homomorphism from $G$ to an abelian group. A `CompactDeterminantLift` consists of $b\in G$ and a continuous map $d:K\to P$ preserving the identity, with $b^{-1}d(t)b\in K$ and $D(d(t))=D(t)$. We identify parabolic elements with their images in the ambient group in these formulas.

`CompactDeterminantLift.convolution_span` concerns inputs with left transformation law
\[
 \phi_i(qg)=\delta^{1/2}(q)\xi_i(D(q))\phi_i(g).
\]
Suppose the common kernel is left invariant under all elements sufficiently near the identity in $K$. The induced convolutions, multiplied by the inverse determinant characters, span a finite-dimensional space as both $i$ and the complex parameter vary. `eventually_left_fixed` supplies the kernel condition for an adelic test invariant under the infinite factor of a maximal compact, using its finite open level and the decomposition of the maximal compact.

The proof derives the left transformation law for the convolutions from the integral and cancellation of opposite height powers. Their right invariance follows from `IsIwasawaCompact.inducedConvolution_mul_right_of_mem`. Thus the untwisted family transforms on the left by the half modulus alone, and on the right, near the identity in $K$, by the inverse determinant characters.

For $x=bk$ compare right translation by $t$ with right translation by $x^{-1}d(t)x$. Both multipliers are near the identity for $t$ sufficiently near the identity, and their determinants agree. The second translation is left translation by $d(t)$, whose half modulus is one by right $K$-invariance of the height at $x$. It follows that the function on $K$ taking $k$ to the tuple of all untwisted values at $bk$ is locally constant. This is `locallyConstant`, with a general family of right characters.

By compactness there are only finitely many such tuples. Iwasawa decomposition gives $G=P b K$, so every tuple of values is a scalar multiple of one of those finitely many tuples. `finite_span_of_finite_rows` realizes the sections in the image of a linear map from functions on that finite set. This proves `finiteDimensional` without a finiteness assumption on the characters.
