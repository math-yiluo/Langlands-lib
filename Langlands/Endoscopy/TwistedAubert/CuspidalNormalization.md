# A common normalization for a cuspidal word and its reversal

Let \(W\) be a word of supercuspidal classes over a p-adic field \(E\),
with positive total rank \(n\). Assume all ranks are equal and that reversal
pairs the classes under the pinned twist \(\theta\) for an involution
\(\sigma\) of \(E\). Fix a nontrivial unitary additive character \(\psi\)
invariant under \(\sigma\). These are the pairing and character conditions
of `CuspidalReversalStatement`, with arbitrary word length here.

`CuspidalWord.shape` is the ordered block shape \(B\) of the ranks and
`blocks` is the family of chosen representatives. Write \(\rho\) for their
external tensor `tensor` on the product Levi. The map \(R\) called
`reverseTensor` is the canonical reindexing of this tensor onto the tensor
for the reversed word. Write \(I\) and \(I'\) for the normalized inductions
in the two orders. In each, `ev` evaluates a section at the identity.

`CuspidalNormalizationStatement` asks for a complex linear automorphism
\(A\) of the space of \(\rho\) with the following properties.

* If \(m,m'\) in the product Levi have embedded matrices related by
  \(\theta(m)=m'\), then \(A\rho(m)=\rho(m')A\).
* Every linear automorphism \(S\) of \(I\) intertwining its action with the
  twist and satisfying \(\mathrm{ev}\,S=A\,\mathrm{ev}\) fixes every
  Whittaker functional for the entrywise character of \(\psi\).
* The same conclusion holds for every such automorphism of \(I'\) with
  evaluation action \(RAR^{-1}\).

This is an internal normalization lemma for the two inductions in
`CuspidalReversalStatement`. The tensor action is common because passing
from the opposite parabolic to the standard parabolic in reverse order
reindexes the tensor. The proposed normalization uses the product of
Whittaker functionals on its factors. Evaluation at the inverse signed
block reversal can then test the induced action as in `LongCoefficient`.
Existence of the two induced automorphisms and the signed terminal
comparison are separate assertions.
