# Classical scalar formulas for the normalized integrals

`levelScalar` is the product of the inverse lambda factors on a folded
inversion set and `RelativeGrading.signedPinned` on the associated weight
inversion set, evaluated at `weightShift z`. The twist \(z\) is a finite
complex combination of split central cocharacters.

Consider a pair of successive compact Weyl lifts and a compact direct
lift. Assume the hypotheses for `RootModel.levelGrading`, a realization
of the folded path, relative signed permutations \(p,q\), and the
action of the direct representative on the split centre by \(qp\).
`ActsOnCenter.split_direct` pulls the final regular element back to
the initial split part in two ways. The inverse signed action of \(qp\)
agrees with the successive inverse actions. The transport identities
of the weight path ensure that each cocharacter used in the adjoint
calculation belongs to the appropriate split centre.
`ActsOnCenter.crossings_direct` deduces equality of the two final
chambers' crossing sets from the initial chamber.

`RootModel.integral_scalars` applies `RelativeGrading.pinned_products`
with the degree identity `RootModel.levelGrading_axis`. It identifies
the scalar fields of the three `IntegralData` records `pinnedAt`,
`pinnedAfter` and `pinnedAt` for the direct lift with `levelScalar`
on the first, second and direct inversion sets, respectively. The
second scalar uses the parameter transported by the first lift.
The direct scalar uses the equality of crossing sets above. The
representatives need only induce the specified central actions for this
calculation. The comparison of the operators themselves also involves
the action of their discrepancy on the inducing representation.
