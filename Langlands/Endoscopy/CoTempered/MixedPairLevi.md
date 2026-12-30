# The twisted Levi identification on pure tensors

This module, in the namespace `Langlands.Endoscopy.TwistedGL`, computes the twisted Levi
identification `leviIdentification` of
[`LeviTensorNormalizationStatement`](../TwistedGL/LeviTensorNormalizationStatement.md)
on pure tensors. From this it derives a pure-tensor test for the Whittaker normalization
`IsNormalizedLeviQuotient` of
[`LeviQuotientNormalizationStatement`](../TwistedGL/LeviQuotientNormalizationStatement.md).

Recall that `leviIdentification` is the composite of four maps: the reindexing
`thetaTensor` of the block tensor of the pinned pullbacks along the reversal, the
reindexing along $w$, the cast `blockTensorCast` along the equalities of the shapes and
blocks, and the tensor product of the block equivalences $e_i$.

## Results

- `leviIdentification_tprod`: let $y_i\in\pi_i$ and $x_i\in\pi'_i$ with $x_i$ equal to
  $y_{\operatorname{rev}(w^{-1}i)}$ (heterogeneously). Then the Levi identification sends
  $\bigotimes_i y_i$ to $\bigotimes_i e_i(x_i)$. The two reindexings are
  `PiTensorProduct.reindex` (`reindex_tprod`), the cast is computed by
  `blockTensorCast_tprod`, and the last factor by `PiTensorProduct.map_tprod`.
- `tensorContraction_mem_functionals`: let $\Omega_i$ be Whittaker functionals of the
  blocks $\pi_i$ for the generic characters of $\psi$. Then the contraction
  $\ell = \bigotimes_i\Omega_i$ (`tensorContraction`) is a Whittaker functional of the
  inducing Levi representation at parameter $0$ for `leviWhittakerCharacter`. At
  parameter $0$ the determinant twists are trivial
  (`determinantComplexPower_zero`, `twist_one`), so the Levi representation is the block
  tensor representation. On pure tensors the transformation law is the product of the
  laws of the $\Omega_i$, and `PiTensorProduct.ext` extends it to all tensors.
- `tensorContraction_ne_zero`: the contraction of nonzero functionals is nonzero. Choose
  $x_i$ with $\Omega_i(x_i)\ne0$ and evaluate at $\bigotimes_i x_i$.
- `isNormalizedLeviQuotient_of_tprod`: suppose block equivalences $a$ of the row standard
  modules `refinedBlocks` and nonzero Whittaker functionals $\Omega_i$ of these modules
  satisfy two conditions on pure tensors. First, the Levi identification with $a$
  preserves $\prod_i\Omega_i(y_i)$. Second, the tensor product of the quotient maps $q_i$
  carries the Levi identification with $a$ to the Levi identification of the quotients
  with $b$. Then `IsNormalizedLeviQuotient` holds for $q$ and $b$, with the Levi
  functional $\ell = \bigotimes_i\Omega_i$. Both identities extend from pure tensors to
  all tensors by `PiTensorProduct.ext`. $\ell$ is a nonzero Whittaker functional by the
  two previous results.
