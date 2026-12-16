# The positive Borel and the principal centralizer

Let \(p\) be a split pinning over \(k\) satisfying `GoodCharacteristic k p.base`.
Use the positive Borel and unipotent subgroup of `Langlands.Ngo.PrincipalBorel`
and the lowering element \(f=\) `principalMinus p`.
Write \(A_n\) for the height spaces, \(F=\operatorname{ad}(f)\),
\(C=\ker(\operatorname{ad}(x^+))\), and \(C_n=A_n\cap C\)
(`principalCentralizerGrade p n`).

`PrincipalBorelStatement` asserts the internal direct sum
\[
 \operatorname{Lie}(B)=F(\operatorname{Lie}(U))\oplus C
\]
inside the ambient Lie algebra, and injectivity of \(F\) on
\(\operatorname{Lie}(U)\). The two summands are the image and the kernel
subspaces in the ambient vector space. Their supremum is the Borel Lie
algebra and their intersection is zero.

The centralizer is the sum of the \(C_n\) for \(n\ge 0\), vanishes in
negative degrees and has dimension equal to the rank of the character
lattice of the full pinned torus. For each \(n\ge 0\) one has
\[
 A_n=F(A_{n+1})\oplus C_n,\qquad
 \dim C_n+\dim A_{n+1}=\dim A_n.
\]
At height zero this uses the entire toral Lie algebra. Thus a torus has
\(C=C_0=\operatorname{Lie}(B)\), with the first summand zero.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.2 p. 9 immediately after Lemma 1.2.1 (direct sum),
and p. 10 (weights on the slice), `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The graded summands, injectivity and dimension identities are derived from
the bounded graded action. The statement concerns the linear decomposition
used in the argument for the slice.
