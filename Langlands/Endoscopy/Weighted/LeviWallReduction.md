# Absolute walls and normalization on the covering Levi

This is a derived reduction for the comparison in Mœglin–Waldspurger I.6.3 (13), p. 164. The use of the projected Lie point belongs to the descent in Waldspurger §5.4. The proof combines the first-group wall calculation with the covering Levi realization and comparison of the restricted words.

`leviRootTerm` is the Lie root product used in the orbit embedding. Its nonvanishing uses the roots over symmetric indices on the covering Levi and regularity of the projected Lie element.

`WallPinning` uses a matching on the covering Levi with its given orbit embedding. The hypotheses include the norm and splitting data, the Weil lift and expansion, the two placed pairs of words, absolute tori and representatives for the walls of the first group, and a reference cup with the logarithm and pairing compatibilities. The dual embedding in the adjoint group is required to be injective, commute with the projected torus and give the twisted differential. Both the logarithm and the pairing comparison refer to the signed model constructed from these representatives.

`WallPinning.pair` restricts the two original word cycles and their frames to the reference action. `realization` instead uses the corrected cycles. The first-group calculation supplies the simple reflection tests, and the two pinning transports give a realization on the covering Levi. `reference` uses the raw reference formula to identify the value of this model with the scalar of the restricted pair. Consequently `relative` gives the inverse of this scalar as the relative constant.

`compare` takes a `WordPair.Comparison`, which transports the coefficient action and trace, compares the pairings and relates the frames up to the specified changes. Equality of the restricted scalars gives equality of relative constants. `normalized` concludes that the first relative constant is one if the second matching also has `UnramifiedData`. The comparison and the reference hypotheses are required. Only the reference matching needs this unramified condition.
