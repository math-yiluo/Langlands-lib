# The transfer row at a visible product index

Fix a Levi position with `ProductData` and a visible stable elliptic label.
`ProductData.image_present` uses the transfer and basis conditions in
`visible_iff_image` to obtain an image in the extended source basis.
The toral image condition puts the image over the identity.
`visibleParts` uses `Coverage.projectIdentity` to split the image into
an original extended index over the identity and a bounded extended
endoscopic index at the added places. In the notation of
`UnramifiedEllipticCoefficients`, the latter has type `I.Stable`,
corresponding to \(L^{\mathcal E}\). Membership in `I.stableClasses`,
the subset \(L\), does not follow from this projection. `image_parts`
recovers the image and `parts_unique` uses injectivity of the product
indexing to show that both parts are forced.

The transfer row at the added index is nonzero. Indeed, the original
index supplies the argument needed in `OrdinaryProducts.stable_ne_zero`.
If the row were zero, `transfer_law` would make `I.stableOrbital` at
the added index vanish on every test.

For a proper lift and a given factorization of the enlarged image,
`ProperLift.hasRow_iff_image` identifies the possible rows.
`Realizes.properPairs` equates the value of `J.stableOrbital` on the
target test to the value of `I.stableOrbital` on the source test at
their respective added indices for every inserted pair. This comparison
requires no stability of either added distribution. The source transfer law
therefore gives an `AddedRow`. Source coverage, measures and independence
on finite tests allow `AddedRow.unique` to identify any other such row
with it. For the distinguished position the result follows from
`projectStable_spec` and uniqueness of the product factors. These two
arguments give `ProductLift.hasRow_iff_visible` for an arbitrary lift.

`ProductLevels.row_iff_factors` applies this result with independence
from the measured product levels. Under a bijection of ordinary classes,
a specified transfer vector gives the row exactly when its individual
transfer factors agree with the entries at the projected source index.
`Changes.Coordinate.of_factors` uses the forward construction of the row
together with the orbital comparison, transport and flag hypotheses.
`Coordinate.nonzero` excludes a zero transfer vector at any such
coordinate. The arithmetic identifications themselves are inputs here.
