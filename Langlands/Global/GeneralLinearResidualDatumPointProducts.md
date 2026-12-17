# Pointwise inversion products and the initial coefficients

Given a parameter family \(s:X\to\mathbf C^b\), labels \(L\) and a
permutation \(w\), `gapProductSpan s L w` consists of functions on \(X\)
that agree with a pullback of a member of `inversionProductSpan L w`
whenever all real differences \(\Re(s_j-s_k)\), \(j<k\), exceed some
common real number. This number may depend on the function. Taking the
maximum of thresholds proves closure under addition and the congruence
lemma. Precomposition simply restricts the region of agreement.

`DatumGramContour.singletonParameter` collects the real and imaginary
coordinates of the initial chart. `HasPointInversionProducts` requires
membership of each pointwise intertwiner on this family in the space
for its source-to-target slot permutation. It imposes no uniform threshold
across adelic points.

`HasPointInversionProducts.initial` deduces `HasInitialInversionProducts`
under the hypotheses of `exists_initialPlaneCoefficient_sum`, including
the compact additive adele quotient, split-centre triviality and the
cuspidal datum section condition. The finite evaluation formula provides
a fixed linear combination of the pointwise functions. This combination
lies in the submodule. By `singleton_re`, the inequalities for the chart
parameters are exactly the inequalities for the real centres. Taking the
maximum of the threshold for the combination and that for the evaluation
formula gives the required agreement for the averaged coefficient.
