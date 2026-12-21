# The Levi grading from nested restrictions

`LocalFamily.LeviTowers.grading` uses further proper Levi embeddings for
each source Levi and each extended stable datum. On the source it takes
the joint kernel of the further constant terms intersected with the
invariants of the specified Weyl group action. On the stable side it
takes the joint kernel of the further stable restrictions. These are the
subspaces used in the argument of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.1, p. 57, I.4.2, pp. 76–78 and
I.4.12, p. 97, when the indices, proper restrictions and actions are the
ones there. The construction works for a specified list. It assumes
`DescentLaws` in characteristic zero and does not establish completeness
of the lists.

`SourceIncidence` assumes source coherence and coverage up to rational
conjugation by finitely many representatives of the appropriate degrees.
For a representative, `higher` requires a direct embedding for each
further Levi, nested in the sense of [NestedLevi](NestedLevi.md), such
that every direct common regular point is rationally conjugate at the top
to one from a higher degree. Also `normalizes` requires the action on each
common regular evaluation to come from an ambient conjugation $g$ with
the factor $\omega(g)^{-1}$.

`sourceGeometry` proves the criterion of [LocalGrading](LocalGrading.md).
The vanishing hypothesis in that criterion gives zero at the intermediate
point of each direct common regular row. By the orbital restriction formula
these are the evaluations of the further constant term. Separation for
the direct embedding gives zero in the lower quotient. Equivariance on
the common rows similarly gives Weyl invariance by separation for the
first embedding.

`TargetIncidence` requires a direct auxiliary Levi for each further
restriction of a relevant pair. Its upstairs embedding must be nested.
Every direct common regular point must meet an irrelevant or higher-degree
image at the top, up to stable conjugacy and auxiliary central translation.
`targetGeometry` proves that the boundary in [TargetGrading](TargetGrading.md)
separates classes. Indeed it contains all the direct common regular points
by intermediate regularity and the incidence hypothesis, so stable
separation for the direct embedding applies. Vanishing of the detecting
restrictions is therefore sufficient for membership in the joint kernel.
