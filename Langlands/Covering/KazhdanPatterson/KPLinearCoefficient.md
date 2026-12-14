# The prescribed linear coefficient at fixed norm

The linear side of the simultaneous spectral comparison assigns a coefficient to the cuspidal class itself. Its prescribed value uses a spherical realization with an attached system, a real norm label, local distribution characters of lifts at the test places and an archimedean operator trace. The same class may have several such presentations.

`kpLinearCoefficient` takes the norm and archimedean factors as functions of the spherical family, the finite factors as functions of its fixed-rank class, and a default function on all positive-rank classes. For a represented class it chooses a spherical index above it, forms the product over the finite test set on the given norm slice, and multiplies by the archimedean factor. For a class outside the image it uses the default function, as shown by `kpLinearCoefficient_of_outside`.

`kpLinearCoefficient_apply` assumes that both norm and archimedean factor respect equality of fixed-rank classes. The map into the positive-rank classes is injective at a fixed rank, so the chosen index and any given index above that class give equal finite factors, norm labels and archimedean factors.

`kpLinearCoefficient_eq` specializes the finite factors to `kpLinearLiftCharacter` evaluated at the given local tests. For each place the local component and lifting hypotheses identify that distribution with the one in the prescription. This uses `kpGoodRegularSupport` and Mezo's first assumption via `kpLinearLiftCharacter_eq`. Taking the product gives one coefficient simultaneously valid for all the local models. The theorem leaves the norm and trace inputs abstract and establishes no summability or trace comparison.
