# Simultaneous central labelling on the rank-two cover

`kpArchCentralLabels` proves `KPArchCentralLabelsStatement`. The proof starts with the weak adelic labelling from `KPTraceCoverData.exists_traceCentralLabels`, including continuity of the orbits in the quotient representation.

The pure archimedean projection is onto by `kpPureArchimedeanCover`. For any element of the adelic cover choose a pure archimedean element with the same infinite projection. Removing it on the left leaves an element commuting with the whole archimedean subgroup by `kpCommute_archimedean_finite`. On each irreducible subspace the restricted action is continuous by unitarity and orbit continuity. Hence `kpArchCentralScalar` gives one scalar for each central enveloping element there, valid for all Haar measures and test functions.

The quotient $L^2$ space is second countable, so the orthogonal family of nonzero summands is countable. `encode_joint` injects the range of the pairs consisting of the previous label and the whole scalar function into the reals via the naturals. It extends the labelling to all subspaces and the two decoding functions to all real inputs. Decoding the first component recovers the weak equations.

Fix a subfamily, a label, a central element and a test. Subtract the scalar multiple of the integrated test from the integrated translated test on the ambient space. `integrated_subspace` moves the inclusion of any closed invariant summand through the Bochner integral. The difference therefore vanishes on each selected summand by decoding the second component. Its kernel is closed, so it contains the whole closed sum. Applying `integrated_subspace` again to the inclusion of that sum gives the asserted identity on the label space.
