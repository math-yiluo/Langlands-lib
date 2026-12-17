# Identifying an adic completion with the closed unit ball

`Langlands.AdicUnitBall.comparison` proves `ComparisonStatement` by comparing the congruence and metric filtrations directly.

For an element of the completion, take a compatible sequence of representatives. The norm test for membership in \(I^n\) makes their images Cauchy. Their limit is within \(c^n\) of the image of **every** representative modulo \(I^n\), by closedness of the ball. Thus any choice of representatives gives the same limit since \(c^n\) tends to zero. Constant representatives give the extension property. Taking sums and products of representatives and using continuity gives a ring map.

If two limits agree, the ultrametric inequality puts the images of the two level-\(n\) representatives within \(c^n\) of each other. The norm test gives equality at every level, hence injectivity. At level zero we can take the representative zero, so every limit has norm at most one. Conversely, approximate a point of the closed unit ball to within \(c^n\) for each \(n\). The ultrametric inequality and the norm test make these approximations an `AdicCauchySequence`, which supplies the desired preimage.

For uniqueness, the difference between an element and a level-\(n\) representative lies in the kernel of evaluation, hence is divisible by the image of \(\pi^n\) in the completion. Any extension with values in the closed unit ball therefore gives the same \(c^n\) error bound. Uniqueness of limits finishes the argument.
