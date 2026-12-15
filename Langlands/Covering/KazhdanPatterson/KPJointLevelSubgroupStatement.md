# Joint levels in the adelic cover

`KPJointLevelSubgroupStatement` relates two notions of finite level used
in integrated actions. Fix a rank-two trace cover with twist zero and a
finite set of finite places whose complement among finite places is tame.
Choose local splitting data and open subgroups of the twisted covers at
the selected places. Take the subgroup generated in the restricted product
by these subgroups in the selected coordinates and the outside level.

Its image by `traceFiniteMap` is a finite-level subgroup in the sense of
`IsFiniteLevelSubgroup` for `kpCoverProjection`. Thus it lies above the
finite adeles and contains an identity neighborhood there in the covering
topology. This internal statement lets the joint fixed condition on a
label space give finite invariance on the full cover. It makes no
compactness claim for the selected open subgroups.
