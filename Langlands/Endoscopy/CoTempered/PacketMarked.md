# The comparison at a marked packet occurrence

`PacketSeries.MarkedInput` collects the data for applying the diagram of
AGIKMS, Theorem 6.5.1, to the selected summand of §6.4. It uses the
compact induction determined by the marked packet parabolic and the
mixed family of `PacketAnalytic`. Besides those data one needs the GL
models for the sorted factors, the action on the residual inclusion,
the opposite Jacquet filtration, the convergent reordering integrals
and identity tests, the flag and Jordan–Hölder conditions, the GL block
image and the reflection identity. The Jacquet and reordering tests
are formulated uniformly in the binary coordinates of the maximal
induction.

`MarkedInput.mixedAt` obtains these coordinates using `starBlockModel`
at the marked occurrence. The two inner tensor projections give the
quotient slices. The identity tests give the reordering models in the
same fine chart. At even Arthur length the inclusion of the residual
summand is surjective, so the action on that inclusion determines the
entire middle operator. At odd length only the action on the inclusion
is used. These constructions give `StarMixedAt` with injectivity of the
maximal map left to the packet argument.

`AtKey` makes this criterion available for an arbitrary key. For an
actual `StarSelection`, `selectedAt` rewrites the chosen index and uses
the equality with the paired operator of the packet. `selectedTest`
then applies `starMixed` with `normalizedProductOn`, the packet input,
normalization and multiplicity one. It gives a column on which the
scalar equation implies `StarTest`, as required for Corollary 6.5.2.
The scalar equation itself is a separate arithmetic assertion.
