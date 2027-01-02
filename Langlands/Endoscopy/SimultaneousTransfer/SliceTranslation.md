# Relative factors on centralizer slices

For a matching pair \(x=(\delta,p)\) and another pair
\(y=(\epsilon,q)\), use the displacement
\((\epsilon\delta^{-1}, qp^{-1})\) in the product of the auxiliary and
source groups of rational points. `sameSlices` requires that the two
components centralize the respective twisted elements of \(x\) and that
the projected matches have common norm conjugators. The first displacement
uses the auxiliary point upstairs, so the two lifts are distinguished.

`LocalMatching.SliceTranslation` specifies a subgroup of this product
and root and pairing translation data on it. For all displacements in a
neighborhood of the identity, a pair satisfying `sameSlices` must have
displacement in the subgroup and satisfy the comparisons of
`Bifactor.Translation.Describes` there.

`sliceVariation_of_translation` proves that these pointwise hypotheses at
each matching pair imply `SliceVariation`. On a norm track, continuity of
the source coordinate follows from properness of the joint orbital map.
Together with continuity of the auxiliary coordinate this gives convergence
of displacements to the identity. The track supplies common conjugators,
and the two slice conditions give centralizer membership. Near the center
we therefore have a function into the indicated subgroup. Extend it by
one elsewhere. The induced topology gives convergence in the subgroup,
which is nonarchimedean as a subgroup of the product of the two rational
point groups. Apply `Bifactor.Translation.variation` to this function.
No openness condition on the subgroup is needed.

This supplies a sufficient condition for using the relative factor of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1–I.2.2, pp. 28–33 and I.2.4, pp. 34–35, on the local
centralizer slices. The translation formulas themselves are input data.
