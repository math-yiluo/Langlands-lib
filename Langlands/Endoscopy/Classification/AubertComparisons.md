# Both virtual transfers at one co-tempered key

`AubertComparisonsStatement` isolates the two distribution identities used together in `LocalAubertStatement`. This is a derived form of the transfer step of AGIKMS §5.4, Theorem 5.4.1, using the signed virtual characters of `LocalAubertTransfer`. The comparison is conditional on geometric data at the fixed key and on the two character relations at the exchanged tempered key.

For a single family `U` and comparison `Y` it asserts the existence of the degree and co-temperedness bounds `cl` for the two ordered factors, together with both of the following identities.

* On every matching principal pair, the twisted general linear distribution `Y.cuts` equals the zero-component virtual sum on the connected classical test.
* For each component and every test supported there, on every matching ordered pair the ambient virtual sum equals the product of the two virtual sums evaluated at the keys of the chosen twists. The first test belongs to the positive factor. This includes the outer component when present.

The sums are in the row normalization of `LocalAubert`. The signs belong to the involutions and the weights in the cuts. The separate identification of the twisted character with a scalar multiple of `Y.cuts` is the `Normalized` input of `LocalAubertStatement`.

## Geometric and packet hypotheses

The models giving `U.J` realize induction on the ambient cuts and both systems of factor cuts. Relabeling compares their rows with the standard packet rows. The ordinary catalog in the split case and the kinds of the inner factors control discriminants. `PrincipalGeometry` uses the same ordinary cuts and relabeling at zero, one rational norm datum and measures at both keys, a family of twisted cuts and the conditions on their translated levels in `RationalRays`.

For each ordered transfer, a `GroupChart` reads the fixed matching relation in rational coordinates. Every mixed positive and negative orbital evaluation on the paired tests must be a scalar multiple of a stable regular evaluation there. `LeviCharts` supplies the analogous Levi test data with local solutions. A reference chart for the same relation supplies simultaneous transfer coordinates and `ProductTests`, including the possible interchange of factors. `Restriction` and `ClassDescent` impose the measured restriction and class partition conditions.

The field models, packet coordinates, common twists and catalog choices specify the exchange of blocks and the map on component generators. `OriginalRows` compares regular rows with the exchanged key when the component determinants, ordered groups and twisting characters agree. The hypotheses include `ECR1` and `ECR2` only at the exchanged key. The statement does not construct the charts or assert that an arbitrary packet table has such choices.
