# Stable matching and detection at a nonsplit place

`DetectingPair` records a local factor of the regrouped representation, a family of functions on the CM groups and a function on the unitary group at a finite place of the real subfield. The functions satisfy `IsMatchingFactor` for the two specified Haar measures, and the product on the fibre detects the local factor in the sense of `RealBaseFactor.DetectsProduct`.

At a nonsplit place where the involution is quasi-split, `RealBaseAction.nonempty_detectingPair_nonsplit` gives such a pair assuming `HarrisClozelTwistedTraceNonvanishing` and the occurrence of an irreducible admissible representation at the unique CM place.

## Origin and proof

This applies the nonvanishing hypothesis from Clozel (1991), p. 130, in the coordinates of `nonsplitDivisionChart`. The composite chart from points over the real subfield cancels the identification with the unique CM factor. Hence `divisionRealBaseLocalTwist_units` and `nonsplitPlaceUnitsEquiv_twist` give `nonsplitDivisionChart_twist`.

Transport the occurring CM representation to the matrix group. `RealBaseAction.exists_nonsplitFactor` gives the local factor and a twisting isomorphism, which the chart identity turns into an intertwiner for inverse adjoint. The unitary subgroup is closed as the fixed set of this continuous involution, so one can take Haar measures on both groups. Apply the nonvanishing hypothesis to obtain an associated pair with nonzero twisted distribution. The image measures give matching by `nonsplit_matching_measures`, and the pullback of the matrix test to the unique CM place gives detection.
