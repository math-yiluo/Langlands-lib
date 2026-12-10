# Inductions without blocks

Module `Langlands.Representation.NormalizedIntertwining.QuotientImageRankZero`.

## Declarations

- The proof uses `Representation.isIrreducible_of_complex_finrank_eq_one` for the one-dimensional
  complex representation obtained by evaluation. Every invariant subspace has dimension zero or one.
- `QuotientImage.isIrreducible_induced_of_length_eq_zero` shows that `I(π, s)` is
  irreducible for a block shape without blocks. The total rank is zero, so `GL_0(F)` is
  trivial and evaluation at the identity is injective. Evaluation is also surjective
  (`CuspidalSupport.normalizedParabolicInduced_eval_surjective`). The empty tensor
  product is `ℂ` (`PiTensorProduct.isEmptyEquiv`). So `I(π, s)` is one-dimensional.
- `QuotientImage.isIrreducibleHead_range_of_length_eq_zero` shows that for a block shape without
  blocks, the image of every nonzero intertwiner out of `I(π, s)` is an irreducible head of
  `I(π, s)`. The intertwiner and every surjection onto an irreducible representation are
  nonzero maps out of an irreducible representation, hence injective, so all their kernels
  are zero.

## Provenance

This argument treats the case of total rank zero directly by evaluation.
