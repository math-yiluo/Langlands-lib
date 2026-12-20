# Whittaker normalization on the inducing tensor

AGIKMS, Lemma 3.4.1(2) on p. 70, uses the Whittaker-normalized
identification of the inducing data for the upper arrow. The right
rectangle uses the same map on the inducing tensor in the two orders
(p. 72). `IsLeviNormalized` expresses this condition with explicit tensor
indexing. Starting with a vector of the original tensor, apply in order

1. `thetaTensor`, which reverses the factors for pinned pullback,
2. `tensorReindex` for the block permutation $w$ from the pinned parabolic
   to the standard one,
3. `blockTensorCast` identifying this permuted list with the named source
   of the block equivalences,
4. the tensor product of the given block equivalences.

There must be a nonzero Whittaker functional on the original Levi tensor
unchanged by this endomorphism. The Levi character is the product of the
entrywise characters on the blocks. The condition uses parameter zero
because determinant twists are trivial on the unipotent groups and do
not change the tensor carriers. The two equalities in the cast express
actual agreement of the shape and the representation list.

`WhittakerAtZero` records the separate tempered input to the continuation
on pp. 70–71. For the same data, each twisted value on the full normalized
induction at zero must fix some nonzero Whittaker functional there. The
operator is the one specified by `IsTwistedValue`, with the additive
character and self-dual measure in its normalization. The predicate does
not assert existence of a twisted value. It contains no statement on a
quotient or at a nonzero parameter. This module defines both predicates
and makes no implication between them.
