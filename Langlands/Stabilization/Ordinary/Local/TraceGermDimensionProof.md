# Bounding orbital germs via the component test spaces

`traceGermDimension` uses `traceFiberRestriction` for surjectivity of the test map $T$ onto the local quotient and for equality of images under agreement up to conjugation over the full fibers. For component $i$, precompose $T$ with the inclusion of the tests on that component, extending by zero elsewhere. The resulting map $q_i$ is conjugation invariant. It kills tests vanishing on $X_i=\pi_i^{-1}(C)$ by comparison with the zero test.

By `orbitalTraceParameter`, $X_i$ is closed and invariant under conjugation and central translation. The topology on the rational points of the reductive component is Hausdorff, locally compact, totally disconnected and second countable, with continuous group operations. Here the proof uses affineness and finite type of the component and the nonarchimedean local field structure of the completion. In particular the point group is σ-compact. Thus `finiteOrbitImage` bounds the dimension of the range of $q_i$ by $|R_i|$.

Finally, summation gives a surjective linear map from the finite product of the component ranges to the germ quotient. Indeed a test is the sum of the extensions by zero of its component tests, and $T$ is surjective. Finite dimensionality descends along this map and the dimension of the product is the sum of the component dimensions.
