# Restricting radicals to a face Levi

The comparison of height vertices for the local factors of Halleck-Dubé,
Lemma 16.14, equation (16.2.2), p. 154, involves an ambient group $G$, a
base Levi $M$, and a face Levi $L=Z_G(ν)$ containing $M$. This module
derives the radical condition of `LocalFaceIsoHeights` from a condition
on group schemes.

For a face identification `T` let $j$ be `T.embedding`, the resulting
closed embedding of the smaller group into $G$ with image $L$.
`T.PreservesLevi` says that the composite of the smaller base Levi
inclusion with $j$ represents $M$. This yields an isomorphism of the
two base Levis compatible with both inclusions.

`chart_of_centralizer` realizes any rational cocharacter with centralizer
the base Levi by a chart with the same parabolic and the same radical on
rational points. The cocharacter factors centrally through the base Levi,
hence through its chosen maximal torus. For cocharacters on this torus,
equality of parabolics implies equality of radicals by applying the
order-reversing inclusion twice.

`PreservesLevi.restrict` factors the ambient chart vector through $j$.
Its centralizer pulls back to the smaller base Levi, and its contracting
subgroup pulls back to the smaller radical because $j$ is closed.
Conversely `PreservesLevi.extend` composes a smaller chart vector with $j$
and combines it with a sufficiently large multiple of $ν$. The parabolic
then refines the face and the centralizer is the intersection with $L$,
which is $M$. On $L$ the combined cocharacter acts by the original
conjugation, so its contracting subgroup pulls back to the given smaller
radical. Together these constructions prove `PreservesLevi.radicals`.
