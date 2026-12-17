# Tensor products with a finite separable extension over an algebraically closed field

Let \(K/k\) be a finite separable field extension and \(L\) an algebraically
closed field containing \(k\). Write \(\Sigma = \operatorname{Hom}_k(K, L)\)
for the set of \(k\)-embeddings of \(K\) into \(L\). The module
`Langlands.FieldTheory.EmbeddingTensorDecomposition` proves the classical
decomposition
\[
K \otimes_k A \;\xrightarrow{\ \sim\ }\; \prod_{\sigma \in \Sigma} A,
\qquad x \otimes a \mapsto (\sigma(x)\,a)_\sigma ,
\]
for every commutative \(L\)-algebra \(A\) (with \(k\) acting on \(A\)
through \(L\)). This is the classical splitting of the étale algebra
\(K \otimes_k L\) over the algebraically closed field \(L\), base changed
to \(A\).

**Main results** (namespace `Langlands.FieldTheory.EmbeddingTensor`).

- `embeddingTensorHom k K L : L ⊗[k] K →ₐ[L] ((K →ₐ[k] L) → L)`, given by
  \(a \otimes x \mapsto (a\,\sigma(x))_\sigma\)
  (`embeddingTensorHom_tmul`).
- `embeddingTensorHom_surjective`: it is surjective when \(K\) is finite
  dimensional over \(k\).
- `embeddingTensorHom_bijective`: it is bijective when moreover \(K/k\) is
  separable and \(L\) is algebraically closed.
- `evalTensor A σ : K ⊗[k] A →ₐ[k] A`, given by
  \(x \otimes a \mapsto \sigma(x)\,a\) (`evalTensor_tmul`).
- `evalTensor_pi_bijective`: under the same hypotheses, the map
  \(t \mapsto (\texttt{evalTensor}\ A\ \sigma\ t)_\sigma\) from
  \(K \otimes_k A\) to \(\prod_\sigma A\) is bijective.

## Proofs

*Surjectivity of `embeddingTensorHom`.* The embeddings \(\sigma\) are
distinct homomorphisms of multiplicative monoids \(K \to L\), hence linearly
independent over \(L\) (Mathlib's `linearIndependent_monoidHom`). By
Mathlib's `span_flip_eq_top_iff_linearIndependent`, the tuples
\((\sigma(x))_\sigma\) for \(x \in K\) span \(L^\Sigma\). Each of them is the
image of \(1 \otimes x\).

*Bijectivity.* Both sides are \(L\)-vector spaces of dimension
\([K:k]\): the source by `Module.finrank_baseChange`, the target because
\(|\Sigma| = [K:k]\) for a separable extension and an algebraically closed
target (Mathlib's `AlgHom.card`). A surjective linear map between vector
spaces of the same finite dimension is injective.

*Base change to \(A\).* The bijection is the composite of ring
isomorphisms
\[
K \otimes_k A \cong A \otimes_k K \cong A \otimes_L (L \otimes_k K)
\cong A \otimes_L L^\Sigma \cong A^\Sigma ,
\]
namely the commutativity isomorphism, the inverse of
`Algebra.TensorProduct.cancelBaseChange`, the base change of
`embeddingTensorHom` made into an isomorphism, and
`Algebra.TensorProduct.piScalarRight`. On a pure tensor \(x \otimes a\) the
composite gives \((\sigma(x)\,a)_\sigma\), and both maps are additive, so
they agree.
