# Proof of the reduction to the selected regroupings

`criticalChosen` takes the three cases of `Branches` in order. In the
regular case with several blocks and in the nonregular case outside
`Single`, it inserts the corresponding hypothesis off the distinguished
site. At that site it projects the original regrouping from the chosen
one. All the place, operator and spectral data remain unchanged.

In the singleton branch the selected pair is ordered with the plane
first. When the distinguished site is the plane, the second regrouping
gives equality of labels for the companion and the distinguished site.
When the distinguished site is the companion, the first regrouping
provides that equality for the plane. The distinctness in `Pair` gives
distinctness of the simple sites in each case. In the latter order,
`Finset.pair_comm` identifies the excluded set with the one in the
hypothesis. Both original regroupings are obtained by projection.
