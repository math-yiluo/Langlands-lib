# The comparison cocycle for elliptic endoscopy of SL₂

`SL2.cocycleLaw C` proves `SL2.CocycleLaw C` for every choice `C` in the
matrix model of `TransferFactor.SL2`. In the notation of Langlands–Shelstad,
*On the Definition of Transfer Factors*, §§2.6 and 3.5, the comparison of the
χ-data embeddings is a cocycle in the dual torus. The assertion concerns all
comparisons satisfying the defining equation. It does not assert that a
comparison exists for arbitrary input data.

## Recovering the embeddings

The root system on the endoscopic side is empty. The reduced word, the
χ-data cochain and its gauge correction therefore contribute identity
matrices, and the matrix part of the endoscopic embedding is the specified
section $s_H$. In particular, $s_H(w)$ acts on the dual torus by $w$. For a
comparison $c$, the ambient matrix part must be

$$g(w)=j(c(w))^{-1}s_H(w).$$

`ambientPart` defines this function. The equivalence `comparison_iff`
replaces the two existentially quantified matrix parts with $g$ and $s_H$.

## Multiplicativity and the cocycle law

To apply `chiEmbeddingMultiplicative` to $g$, Lean verifies the following
facts directly from the types of the data and the embedding equations.

* Any simultaneous action on the two copies of $\mathbb Z$ preserves the
  root pairing. The action is by signs, and a reflection supplies the opposite
  root and coroot when the sign is negative.
* The two ambient roots are opposite. This gives reducedness and shows that
  the base contains at most one simple root.
* An element outside the index-two kernel acts by the nontrivial Weyl
  element on the endoscopic side. Testing on the dual point of coordinate
  $2$ distinguishes this action from the identity. Thus the reduced word
  on the ambient side cannot be empty. Its first letter provides the required
  simple lift. `DualTits.simpleLifts_of_subsingleton` supplies uniqueness and
  the braid relations.

`ambientPartHom` packages the resulting homomorphism. Substitution in
$g(wv)=g(w)g(v)$, using multiplicativity of $s_H$ and its conjugation action,
gives $j(c(wv))=j(w(c(v)))j(c(w))$. Commutativity of the dual torus and
injectivity of $j$ give the claimed cocycle law.
