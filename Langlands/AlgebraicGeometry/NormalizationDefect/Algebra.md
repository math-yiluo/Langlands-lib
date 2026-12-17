# Specializing the fixed part of a diagonal action

This is the linear algebra used for Ngô's invariant defect in Lemme 5.6.1.
Let \(R\) be local, \(M\) finite free, and \(G\) a finite group with order
invertible in \(R\). For a multiplicative family of endomorphisms \(a_g\),
`fixed` is the intersection of the kernels of \(a_g-1\).

`fixed_rank` compares this module to the fixed part of a vector space \(N\)
over a field \(K\) equipped with a map \(R\to K\). It assumes an isomorphism
\(K\otimes_R M\simeq N\) intertwining the operators on \(1\otimes m\).
Tensor induction extends the compatibility to all tensors.

Averaging the operators gives a retraction onto the fixed submodule. Left
multiplication permutes the summands, and on a fixed element the sum acts
by the group order. Thus the fixed submodule is finite projective and hence
free over the local ring. Its inclusion stays injective over \(K\) since the
retraction also extends. Its image consists of fixed vectors, and the
extended average acts as the identity on every fixed vector. This identifies
the image with the whole fixed space and proves equality of ranks, even when
\(K\) is a residue field.

For a finite free lattice \(L\) with action \(\kappa\), `diagonal` acts on
\((R\otimes_{\mathbb Z}L)^\vee\otimes_R M\) by the dual of
\(\kappa(g^{-1})\) after scalar extension and by \(a_g\).
`diagonal_mul` checks the product rule on pure tensors. In `diagonal_rank`
the base change isomorphism for tensor products is combined with that for
duals of finite free modules. Evaluation on \(1\otimes l\) verifies the
contragredient action after base change. The conclusion then follows from
`fixed_rank` for the diagonal operators.
