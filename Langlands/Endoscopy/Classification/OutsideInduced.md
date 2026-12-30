# Full induction at an additional finite place

Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 43–45, (1.5.1)–(1.5.2), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §2.5, pp. 32–33, extend the local packet by full parabolic induction, retaining the inducing pairing. In particular, the extension does not assert that all resulting models are irreducible or unitary. `OutsideInducedStatement` gives a nonvanishing criterion for their contribution at the shifted origin in the comparisons of Arthur §7.4 and Mok §8.4.

Fix a [positive presentation](PositivePresentation.md) of an enlarged parameter, a [connected inducing row](InducingRow.md) at its bounded residual key, general linear field charts and a normalized parabolic as in [full induction](PositiveInduction.md). Assume the extension range there, including Arthur's condition on the general linear standard product in the nonunitary-group cases. Every full induced model attached to a row occurrence is admissible and nonzero.

Suppose the residual packet has at least one occurrence. Write $a$ for the inducing row's lift of the Arthur class. For every nonzero complex number $c$, the distribution

$$
f\longmapsto c\sum_j \langle a+a,j\rangle\operatorname{tr} I_j(f)
$$

[detects a level](OutsideTensor.md) inside any given open subgroup of the connected target. Here the $I_j$ are the full induced models, with every occurrence of the connected row included. The two copies of $a$ account for specialization at the Arthur class and the shift in the character expansion. The argument uses only their image in the residual full component group. For even orthogonal groups the choice of connected representatives is part of the input. The comparison with a transferred test and any outer averaging are separate from this assertion.
