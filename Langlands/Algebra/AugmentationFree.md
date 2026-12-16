# Generators lifted through a nilpotent augmentation ideal

Let \(F\) be a field, \(A\) an associative unital \(F\)-algebra and
\(\varepsilon:A\to F\) an augmentation, i.e. an \(F\)-algebra map.
Write \(J=\ker\varepsilon\) and suppose that \(J^n=0\) for some natural
number \(n\). Here products of subspaces are spans of products. The order of
multiplication matters, as \(A\) need not be commutative.

`Langlands.Algebra.AugmentationFreeStatement` concerns a projective left
\(A\)-module \(M\), with its compatible \(F\)-vector space structure, and an
\(F\)-subspace \(E\subseteq M\) such that \(M=E\oplus JM\) as vector spaces.
The subspace \(JM\) is the span of all \(a m\) with \(a\in J\) and \(m\in M\).
The assertion is that there is an \(A\)-linear isomorphism
\[
 A\otimes_F E\longrightarrow M,\qquad a\otimes x\longmapsto a x,
\]
where \(A\) acts on the first tensor factor. The field, algebra and module
may lie in independent universes. No dimension bound is imposed.

## Origin and scope

In the proof of Ngô's Lemma 7.4.11 a splitting of the augmentation quotient
identifies its fibre with such a complement. The free fibre is projective.
In a unital algebra concentrated in finitely many nonpositive degrees with
scalar degree zero, projection to degree zero is an augmentation and a product
of sufficiently many negative-degree terms vanishes by degree. The statement
isolates the resulting ungraded calculation on one fibre. It leaves the
construction of a graded splitting and the passage to local systems separate.

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
  111 (2010), Lemma 7.4.11 on p. 121 and its proof on p. 122.
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
