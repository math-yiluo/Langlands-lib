# Descent of restricted normalized intertwiners

Suppose the coarse and refined unnormalized operators commute with the
embeddings on a common chamber, and the two normalizing factors have the
same numerator and denominator there. On the open locus where the
fine denominators are nonzero, the restricted normalized presentation
satisfies the same comparison with the coarse unnormalized operator, with
the common scalar factors.

The denominator of a rational presentation is analytic and is nonzero
somewhere. Its nonvanishing set is therefore dense. For the ambient
presentation pulled back to the refined parameters, density is part of
`IsRestrictionOf`. Intersecting both nonvanishing sets with the chamber
gives the open set needed by `normalizedHolomorphicAt_of_chamberComparison`.
That theorem descends the restricted refined value along the target
embedding, using its one map on the compact charts.
