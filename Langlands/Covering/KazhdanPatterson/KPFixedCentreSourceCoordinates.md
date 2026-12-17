# Source tensors in restricted trace coordinates

`RealizesKPSourceKernel fArch g` means that the product of the infinite factors of `fArch`, evaluated on the matrix components of an infinite adelic element, equals the smooth compactly supported kernel `g`. The condition leaves the finite entries of `fArch` free.

`RealizesKPSourceKernel.restricted` proves a pointwise identity for any finite set $Y$ and any family of Schwartz–Bruhat functions on the finite local group scheme points. Pull back each selected test along the inverse of `kpLinearCompletionChart` for the canonical comparison of completions. The resulting tuple gives a `kpSourceFamily` whose adelic linear tensor, pulled back along `adelicHomeomorph`, equals `kpLinearRestrictedTest` with infinite kernel `g`.

The proof compares the finite matrix component with `atPlace` via `GlobalizationTensor.finiteComponent_adelicHomeomorph`. The integral subgroup indicator agrees with the spherical unit by `kpTraceStandardCoordinate.level`. Almost all finite components are integral, so the product over all places has finite multiplicative support. Split it into finite and infinite factors and apply the assumed factorization to the latter using `infiniteHomeomorph_infinite`. If every finite component outside $Y$ is integral, the finite product reduces to the selected tests. Otherwise one of the factors is zero, as is the indicator in the restricted test.

This coordinate identity follows from the two constructions of the test functions. It requires no choice of Haar measure.
