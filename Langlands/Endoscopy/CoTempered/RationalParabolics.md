# Rational parabolic systems from standard coatom models

Fix a `CoTempered.RationalRealization` \(D\) over a nonarchimedean local
field \(F\) with concrete group \(G\). The set `D.parabolics` consists of
all subgroups of \(G\) obtained from the images on \(F\)-points of actual
parabolic inclusions via the chart. It includes the whole group.
`standardAt I x` transports the standard point parabolic of a simple-root
subset \(I\) by conjugation by \(x\) and the chart isomorphism.

## Point images and standard representatives

`mem_parabolics_iff` identifies these two descriptions. For a standard
subset, choose a defining cocharacter by `standardCocharacter` and
conjugate it. `exists_dynamicParabolicDatum` supplies a parabolic
inclusion with the required image. In the other direction,
`parabolicDynamic` expresses a given parabolic by a cocharacter.
`standardParabolicClassification` gives the standard subset up to a
rational inner automorphism. `exists_face` expresses this subset as a
finite set of simple roots. A pullback along the inner automorphism on
points corresponds to conjugating the subgroup by the inverse point.

## Maximal proper members

A `StandardModel` supplies a proper concrete subgroup, Levi coordinates,
a `ClassicalLevi.DynamicModel` and comparison of all three subgroups with
the standard family. `CoatomModels` requires one such model for every
coatom, meaning every maximal proper subset of the simple roots.

`CoatomModels.maximal_eq` starts with a maximal proper member of
`D.parabolics`. Write it as `standardAt I x`. By `standardParabolicEndpoints`
the full set gives the whole group, so \(I\) lies in some coatom \(J\).
`standardParabolicOrder` gives the inclusion into `standardAt J x`.
That subgroup is proper by the concrete model and is a parabolic point
image. Maximality on points therefore gives equality. This argument
also applies when there are no simple roots, in which case no maximal
proper member exists.

For a topological group \(G\), `coordinates` chooses such a coatom and
point together and transports the concrete model's Levi and rational
data along the same conjugation. `system` retains the entire set of
parabolics. `realization` packages the chart with those rational data
for every maximal proper member. The constructions are internal
deductions from the results above and `DynamicModel.nonempty_conjugate`.
They require the standard coatom models as input.
