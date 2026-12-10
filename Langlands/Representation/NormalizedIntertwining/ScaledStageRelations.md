# Scaling rational presentations in stages

`scaledStagesRelation` applies to a refinement of a block shape and a permutation
within each coarse block. If two presentations on each coarse block are related
by a scalar after clearing denominators, the flattened presentations are
related by the product of the scalars evaluated on the inner parameters. The
proof uses the product formula for the denominator and multilinearity of
induction in stages.

`scaledComposeRelation` pulls the scalar back along the first permutation in a
composition. It uses the denominator formula for the composite and linearity
of precomposition on intertwining maps.

`isNormalizedPresentation_compose_of_length_additive` identifies the composite
of normalized presentations for a length-additive product of permutations. The
proof applies the cleared cocycle relation to the normalized scaling of a
presentation of the product permutation. It then substitutes the numerator
and denominator of that scaling.

These are algebraic steps in passing from the stages of a refined intertwining
operator to the scalar multiple used to take its residue in Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.2 (i), diagram (1).
