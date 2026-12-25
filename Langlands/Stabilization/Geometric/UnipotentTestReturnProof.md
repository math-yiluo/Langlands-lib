# Passing from tensor tests to the projected return formula

`unipotentTestReturn` supplies the hypotheses of `unipotentProjection`
from the identities on test functions in `UnipotentTestReturnStatement`.

First `project_unipotent_product` treats a product $e\times k$ over a
unipotent label at the original places. If the product is unipotent,
`unipotentMeasureCoordinates` applied to the enlarged elliptic vector
gives the projection. Otherwise the product cannot be elliptic by
`IdentityProducts`. The elliptic support hypothesis makes its coefficient
zero, and every projected measure has zero coordinate there since each
lift has a unipotent label.

By uniqueness of the identity part, the original index has the form
$(p,n)$. Apply the same coordinate criterion to its elliptic coefficient.
For the full group the product lemma applies directly. For a proper Levi,
a nonzero adjoint restriction at $e$ implies that the induced vector at
$p$ is nonzero, since the restriction is a coordinate of that vector.
The induction condition in `IdentityParts` now puts $e$ in the unipotent
range, so the product lemma applies to this row as well.

Finally take coordinate $n$ in the two equivalences of
`unipotentMeasureSplitting`, once for the full group and once for each
proper Levi using the detecting test specified there. Together with the
raw coefficient relation these are all the remaining inputs to
`unipotentProjection`, which gives the two support assertions and the
coefficient identity.
