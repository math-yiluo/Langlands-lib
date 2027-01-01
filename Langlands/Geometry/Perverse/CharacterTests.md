# Affine tests and finite monodromy twists

[`ArithmeticWeightLE`](ArithmeticVanishing.md) denotes the upper weight bound at a real number \(w\)
on the Weil realization of an arithmetic complex. It is preserved by
isomorphisms and pullback, and reflected by surjective pullback on
mixed complexes. The latter assertion uses `boundOfSurjective` and the
comparison isomorphism for realization of pullback.

Let \(K\) become the tensor unit after pullback along a surjective finite
étale map \(p\). The monoidal isomorphism for pullback and the right
unitor give \(p^*(A\otimes K)\simeq p^*A\). This proves two implications
used in testing weights on the relative line.

* `Tested.tensor` pulls the perverse, mixed and affine test conditions
  for \(A\) up to the cover, transfers them across the isomorphism and
  descends them to \(A\otimes K\) by `Tested.of_cover`.
* `RealizedUpper.of_tensor` takes the bound on \(A\otimes K\) back to
  the cover, uses the same identification and reflects the bound to
  \(A\). This implication assumes mixedness of \(A\) and does not
  require perversity.
