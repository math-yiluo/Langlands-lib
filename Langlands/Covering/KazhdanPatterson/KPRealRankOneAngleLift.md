# The real rank-one angle chart on a cover

For adjacent coordinates \(i,j\), the real signed Weyl chart at \(x=\cot\theta\) has an upper root factor with parameter \(-\cos\theta\sin\theta\), a positive coroot with parameter \(\sin\theta\), and a compact rotation by \(\theta\). The angle satisfies \(0<\theta<\pi\).

`kpRealRankOneAngleLift` proves the factorization stated by `KPRealRankOneAngleLiftStatement` on a topological group cover of \(\mathrm{GL}_r(\mathbb R)\), given a continuous upper root lift starting at the identity. The real rotation and positive coroot curves each lift uniquely from the identity, and their addition laws follow by uniqueness of continuous lifts. On the angle interval the two sides of the factorization lift the same matrix identity, `adjacentSignedChart_real_factor`. They agree at \(\theta=\pi/2\), where both root parameters vanish and the positive coroot is the identity. Uniqueness on the connected interval proves equality of the lifted expressions.

The chart gives coordinates for the real simple-reflection integral in Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6, pp. 101–102.
