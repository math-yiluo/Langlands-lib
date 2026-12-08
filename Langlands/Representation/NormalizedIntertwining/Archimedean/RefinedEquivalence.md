# Induction in stages for compact-finite functions

Mœglin and Waldspurger identify induction from presented blocks with induction from the flattened
list of blocks in *Le spectre résiduel de GL(n)*, §I.11, p. 641. The exponent on a flattened block
is the sum of its exponent inside the presentation and its exponent in the coarse induction.

`refinementEquiv` realizes this identification for scalar function models over an `RCLike` field.
In each direction the proof transforms the coarse block slice on the compact subgroup by the
tensor product of the block equivalences and extends it along the coarse Iwasawa decomposition.
The coarse slice of a refined vector lies in the span of products of compact-finite inner
induced vectors by `slice_outer_mem_leviSpan`. Conversely, `transfer_mem_flattenedInduced`
identifies the landing space of the forward map using the factorization of the refined unipotent
radical and the identity of inducing characters on the refined Levi.

The two transfers compose to the identity by `TransferData.transfer_transfer`. The compact
and Lie algebra actions commute with the transfers because they commute with the block
equivalences. The construction uses the block equivalences and compact factors.
