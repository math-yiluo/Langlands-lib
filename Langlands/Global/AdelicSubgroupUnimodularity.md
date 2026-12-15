# Unimodularity from local subgroup conditions

`Langlands.Global.AdelicSubgroupUnimodularity` concerns the adelic points of an affine group scheme locally of finite type over a number field. Let $C$ be a closed subgroup. Suppose membership in $C$ means precisely that the joint infinite component belongs to a closed subgroup $R$ and each finite component belongs to a closed subgroup $D_v$. If the modular characters of $R$ and all $D_v$ are trivial, then so is that of $C$.

This is a local-to-global criterion motivated by twisted centralizers in orbital integration. It extends the idea of `AdelicGroupPoints.modularCharacter_ofPlace` to intersections of a subgroup with the local factors. The separate condition on the joint infinite group allows the use of a single real coordinate chart.
