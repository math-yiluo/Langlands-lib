# A totally complex number field realizing a given local field

`exists_totallyComplex_completion` gives a number field in `Type` and a
finite completion topologically isomorphic to the supplied characteristic-zero
nonarchimedean local field. The field is totally complex. Two further
distinct finite places are available for the second division completion
and for the split supercuspidal factor in the comparison of
Deligne–Kazhdan–Vignéras, §B.1, printed pp. 78–82.

`CharZeroLocalField.padicField` realizes the local field as a finite
extension of the rational p-adics. Apply `harrisPairedPlaceRealization`
to the degree-one extension in its algebraic closure. The CM base field
and any three of the four distinct places supplied there give the
asserted choices. The completion equivalence at the first place is
continuous in both directions for the canonical p-adic module topology,
which agrees with the supplied topology by `eq_moduleTopology`.
