# The norm-one centralizer in Witt Levi coordinates

Let \(\delta\) be the conjugate of a regular non-elliptic point supplied by `HarrisWittLeviRepresentative`. The normalization of \(\delta\) belongs to the Witt Levi. Its centralizer in the norm-one group is `sliceCentralizer D δ`.

The map `harrisNormOneWittLeviInclusion` embeds the product of the real split factor and the compact Levi factor into the norm-one group by multiplication. The subgroup `harrisNormOneCompactLeviCentralizer D C δ` is the preimage of the slice centralizer under the compact factor of this inclusion. It is closed by continuity of the inclusion and closedness of the slice centralizer.

The split factor commutes with the normalized representative by the commutation of the split and Levi factors. A product \(a_t m\) therefore centralizes the representative precisely when \(m\) does. In the converse direction, `HarrisWittLeviRepresentative.centralizer_lifts` places each element of the slice centralizer in the fixed subgroup of the Levi retraction. Its scale is one, so it admits split and compact coordinates by `harrisNormOneWittLeviProduct`. This proves that the restricted inclusion is surjective. It is an embedding by the Levi product homeomorphism and the parabolic embedding. Together these give the topological group isomorphism `harrisNormOneWittLeviCentralizerEquiv`.
