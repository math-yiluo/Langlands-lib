# Products of local compatible families

In the proof of Proposition 3.5.1, Arthur forms products of compatible local
families with the prescribed unramified factors outside a finite set of
places (*The Endoscopic Classification of Representations*, §3.5,
pp. 161–162, before (3.5.9)). `HeckeFamilyProductStatement` isolates this
step and the recovery of an individual factor for the one-place trace
expansion.

For a finite set \(S\), `finitePlacesIn S` retains the finite places in
\(S\). `HeckeData.ProductAt` requires closure of the symmetric tests under
forming one-place products at each \(v\in S\), and a symmetric test whose
restriction to the subgroup trivial on \(S\) is the specified outside
unit. The latter uses `outsideValue`, including the inverse central
character. `tensor` multiplies this outside value by the given local
functions evaluated on the coordinates in \(S\).

Assuming `PlaceTestsStatement`, there is a unique symmetric representative
of this product. `Represents` requires both pointwise equality and, at
each chosen place, a decomposition as `prodAt` with exactly the given
local test and some test away from that place. This also applies to zero
products. Only the global test is asserted to be unique.

For `FamilySystem.ProductData`, \(S\) contains all infinite places and
\(U\) is a finite set of endoscopic data. The source and the targets in
\(U\) have product data as above. The local orbital rows for each datum
use its global regular indices. `Factors` assumes the following facts.

* Source transfers outside \(U\) vanish on the products in question.
* At finite places outside \(S\), the source and target unit rows agree.
* On products, the global transfer and stable image are respectively the
  products of the local transfer and stable rows on \(S\), multiplied by
  the corresponding convergent outside product and a common weight at
  each regular index.

`Local` requires a single source test at each place matching the given
target tests simultaneously for all data in \(U\). Under these conditions
there is a unique compatible family `Y` satisfying `Assembles`. Its
members vanish off \(U\) and represent the specified products on \(U\).
The simultaneous local matching and the orbital product formulas are
hypotheses. The conclusion concerns actual representatives, so that
their one-place decompositions are available even before passing to
stable orbital images.
