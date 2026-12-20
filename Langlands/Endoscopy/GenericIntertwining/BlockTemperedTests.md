# Product forms and compact Jacquet tests for tempered blocks

The induction in stages argument for AGIKMS v3, §§2.1–2.3, requires comparing Jacquet evaluations in different block orders. For nonarchimedean general linear groups this module gives two inputs for the comparison. Assume the blocks are irreducible and tempered and $\omega$ is a nonzero Whittaker form for the untwisted Levi tensor representation.

## Factorization on pure tensors

`productWhittakerForm_of_tempered` proves `ProductWhittakerForm` for $\omega$. For each block, `exists_block_functional` provides a linear form $\ell_i$ spanning all Whittaker functionals on that block. Here temperedness supplies admissibility. Every slot of the multilinear map induced by $\omega$ is a Whittaker functional when the other vectors are fixed. Applying `exists_multilinear_eq_prod` therefore gives
\[
  \omega(\mathop{\otimes}_i x_i)=c\prod_i \ell_i(x_i).
\]
Each block admits a nonzero Whittaker form by `hasFunctional_block`. It is a nonzero multiple of $\ell_i$, so $\ell_i$ itself satisfies the character identity. In particular `ProductWhittakerForm.pair` applies to every adjacent pair.

## Detection on compact tests

At parameter $s$, `compactCellSections` is the submodule of the induced representation where the scalar Jacquet integrand has compact support on the reversed radical. Right translation by an upper unipotent element changes the integrand by a character value and precomposition with a homeomorphism. Indeed the change of variable in `integrand_ind` is conjugation by the inverse reversed Levi part followed by right translation by the radical part. Hence the submodule is stable.

Suppose a Jacquet family for $\omega$ and the given Haar measure is available. Choose $x$ with $\omega(x)\ne0$. The cell section from `exists_inducedCellSection`, transported to $s$, gives the indicator of a compact open subgroup multiplied by $\omega(x)$ as its scalar integrand. The compact support formula for the family identifies its value with the subgroup volume times $\omega(x)$ at every parameter. Positivity of that volume gives `exists_compactCell_test`.

Finally, if a nonzero Whittaker functional vanished on the test submodule, `ker_le_relations` would place this test in the subspace spanned by the character relations. Every Whittaker functional kills this subspace, including the Jacquet evaluation just found. This contradiction proves `testsOnCell_of_tempered` for each $s$. No convergence in a common chamber for the two orders is assumed.
