# Standard integrals and induction of block maps

In the diagram of Mœglin–Waldspurger, §I.8, the unnormalized integral for the
outer block permutation uses the same radical as its refinement. The ordered
refinement is preserved on the target because the two permutations act
identically on ambient coordinates.

`orderedRefinementInducedMap` induces a family of inner block maps and applies
the inverse induction-in-stages equivalence. Its evaluation is the tensor of
the block maps followed by evaluation at the inner identities and flattening.
`IsIntertwiningIntegral.congr_orderedRefinement` uses tensor reindexing to
identify the corresponding coefficient map on the permuted target. The
comparison of standard integrals then applies on the common radical with
the same Haar measure.
