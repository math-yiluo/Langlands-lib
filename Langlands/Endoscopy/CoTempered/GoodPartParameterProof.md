# Proof of the construction and degree comparison

`goodPartParameter` obtains \(\beta\) from `badParameter`. The numerator calculation `GoodPart.numerator` gives the virtual character difference for the associated Arthur parameters. Evaluating it at the identity yields \(N=b+b+N_g\).

Form a direct sum with pieces given by \(\tau\) and the paired segments in \(m\), initially in the degree given by the sum of their sizes. `segmentParameter` computes its character difference from the original inducing L-parameter. Evaluating this second identity at the identity yields the same degree equation. Cancellation in the natural numbers shows that the size of the proposed sum is \(N_g\).

`realizes_of_degree` now constructs the sum in the prescribed degree. Applying `goodPartRatio` to this realization and the two presentations of \(\beta\) gives the two character identities and the gamma quotient comparison, including the zero-degree clause.
