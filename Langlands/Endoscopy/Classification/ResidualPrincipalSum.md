# Ordered matching sums in the principal images

For transfers `D`, a key $x$, a representative $s$ and ordered cuts $Y$, `Y.PrincipalSum f` represents the source orbital vector of $f$ by a finite sum of target vectors of pairs. Both connected factors of each pair have principal preimages at their own keys. There is no preimage requirement on other connected tests. Under `OrderedResidual.Geometry Y` and the support condition on $f$, `matchesSum_iff` interprets the vector equality as matching of the whole sum.

`PrincipalSum.add` concatenates witnesses using linearity of the source rows. Under `Y.Realizes`, `of_overlap` turns one overlap test into a sum of length one, using `targetVector_eq` to transport the tensor to the ordered keys.

Two sufficient conditions apply to a test supported at $s$.

* `of_rows` assumes `OrderedResidual.Result Y` and `PrincipalRows` on the positive and negative orbital families. For each factor in the sum supplied by transfer, choose a replacement with a principal preimage and the same orbital values on the indicated family. The product formula for a tensor gives equality at each regular parameter, so this replacement preserves the full sum.
* `of_image` assumes `Y.Realizes` and a `ReferenceChart` for the same transfers, key and representative satisfying `Generated`. Thus the projected ambient image is spanned by those projected classes whose specified values are products of the two projected principal values. The proof uses `ReferenceChart.image` and induction on this span. It handles all scalar multiples at once. On a product generator the scalar is absorbed by its positive projected class before lifting. `ReferenceChart.common` then gives an overlap test. The zero class also has a product presentation, which handles the orbital kernel. For a sum, use `ReferenceChart.attain` on the scaled first class and subtract its supported representative from the given test. The difference is still supported and realizes the scaled second class, so the two principal sums concatenate. The scalar step composes the scalars.

The second argument passes between the reference chart and the ordered cuts through single-pair matching on the packet table. It needs neither an identification of their regular index types nor a linear choice of principal preimages.
