# Proof of exterior factorization along a stable splitting

`Langlands.Algebra.exteriorFactorization` proves
`Langlands.Algebra.ExteriorFactorizationStatement`. It supplies the
linear algebra used just after Lemma 7.7.5 in the proof of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4,
printed p. 130.

First identify \(V\) with the image of \(i\). The given complement
then gives an equivalence \(d: V\times U\to W\) carrying \((x,u)\)
to \(i(x)+u\). Applying the exterior algebra functor to \(d\) and its
inverse gives inverse algebra maps. Compose the inverse of Mathlib's
`ExteriorAlgebra.prodEquivTensor` with \(\Lambda d\), using the
underlying linear equivalence between the ordinary tensor product and
the graded tensor product. Evaluating on a simple tensor and composing
the two inclusions with \(d\) gives
\[
 e(a\otimes b)=(\Lambda i)(a)\,(\Lambda j)(b),
\]
where \(j\) is the inclusion of \(U\). Keeping the factors in this
order lets associativity prove the left module identity directly.

If \(a\) and \(b\) have exterior degrees \(p\) and \(q\), the maps on
exterior powers and graded multiplication place the product in degree
\(p+q\). Conversely fix \(n\). For every tensor \(t\), the degree \(n\)
projection of \(e(t)\) lies in the image of the indicated span.
Tensor product induction and homogeneous decomposition in each factor
reduce this to a pure tensor of bidegree \((p,q)\). Its projection is
the original product for \(p+q=n\) and zero otherwise. Surjectivity
of \(e\) and the identity of the projection on degree \(n\) give the
reverse inclusion.

Finally \(\tau i=i\sigma\) and \(\tau j=j(\tau|_U)\) induce the
corresponding identities on exterior algebras by functoriality.
Applying these to the two factors of the ordered product proves
equivariance on simple tensors and hence on all tensors by additivity.
