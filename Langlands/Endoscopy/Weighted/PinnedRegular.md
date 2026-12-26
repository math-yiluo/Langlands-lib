# Standard charts on the pinned matching family

This is a specialization of the geometric comparison in `CommonRegular`
to the pinned row of `PinnedMatching`. In the descent of Waldspurger,
*Le lemme fondamental pondéré pour l'endoscopie tordue*, §5.4,
pp. 153–155, it is important that the charts for the different twists
refer to the same original intersection with the Levi.

`PinnedLevi.Target.Positioned` augments `Covered` with the rational
base, its diagram centralizer data, the comparison of the matching's
lower face with the original intersection, and the integral position of
the matching. `exists_positioned` has the hypotheses of
`Target.exists_covered`. They include the diagram realization,
matching, coordinate and class statements, the group bound, and the
root and chamber data of the pinned row. The proof chooses a rational
base, uses `CentralizerData.matching` to fix the position and then
uses `exists_positioned_matching` to change the realization at that
position. The face comparison holds for every realization there, so it
applies to this last choice. The covers and the refinement are then
chosen for that one matching.

For each twist, `Positioned.aligned` composes the original face
comparison over the separable closure with conjugation to the attached
centralizer. Both maps intertwine the inclusions of the same rational
Levi. `Positioned.chart` applies `CommonTwists.standardChart` for
this alignment with the common refinement, for any ambient character
and twist coefficients. This supplies the geometric and measure data of
the ordinary charts. It leaves the comparison of transfer factors
separate.
