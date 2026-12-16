# From Lie invariants to an integral rank

The toric rank calculation in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, p. 49 after Corollary 3.8.3, involves the same
invariants as the conductor in (3.7.4), p. 47.
`invariantFormsLieEquiv` gives the comparison on vector spaces.

Let \(P\) have character lattice \(X\), let \(H\) be a subgroup of
its Weyl group, and let \(K\) be a field. Scalar extension identifies
additive forms \(X\to K\) with the dual of \(K\otimes_{\mathbb Z}X\).
The equivalence restricts to \(H\)-fixed subspaces. On \(1\otimes x\)
the contragredient action by \(g\) evaluates the original functional
at \(1\otimes g^{-1}x\). The two fixedness conditions thus correspond
by inversion in \(H\).

For finite free \(X\) and finite \(H\) of order invertible in \(K\),
`finrank_fixedSpace_lieAction` applies `finrank_invariantForms` to
identify the fixed dimension with the integral rank of \(N_H X\).
For a homomorphism \(\pi\) into the Weyl group with such image \(H\),
`conductor_add_normRank` proves

\[
  c(\pi)+\operatorname{rank}_{\mathbb Z}(N_H X)
       = \operatorname{rank}_{\mathbb Z} X .
\]

The proof cancels the subtraction in the conductor using the dimension
bound for a subspace, then uses invariance of finite rank under duality
and scalar extension. The equality here concerns the lattice. Identifying
its norm image rank with a geometric toric rank is a separate step.
