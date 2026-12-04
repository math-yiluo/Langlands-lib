# Reindexing normalized induction on a common Levi

`commonLeviNormalizedInductionReindex` compares normalized inductions along a fixed dynamic parabolic of a group over a nonarchimedean local field. The anchor cocharacters have the same centralizer. The target inducing action is the source action pulled back by the literal identity of the two Levi point subgroups.

The equality of the centralizer subgroups gives an induction equivalence by `normalizedInductionSubgroupCongrEquiv`. The resulting pullback restricts the identity of the ambient group, so its underlying point map agrees with `leviChange`. The identity of the inducing carrier identifies these two pullback actions. This comparison is used when the parabolic in Waldspurger V.1.1 is fixed and its common Levi is described by another cocharacter.
