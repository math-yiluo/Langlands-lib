# Recursive transfer on test distributions

`StarDistributionFactorsStatement` is a reduction for the ordinary and twisted comparisons in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, Lemma C.3.1, Proposition C.4.1 and Corollary C.4.2, pp. 170–174](https://arxiv.org/abs/2410.13504v3). It uses `StarDistributionDescentStatement`, `StarDerivativeBoundStatement` and `StarSplitDerivativeStatement` as implications.

Take a set of `StarJacquetFactor` calculations. Each gives the twisted highest derivative up to a scalar, vanishing at the next order, and a sign at orders zero and one. The target packet is multiplicity free with a specified occurrence.

For a pair of factors, `Transfer` requires the negative and positive counts of the selected copies, separating evaluations on the ambient formal spectrum and bilinear pairings on the two stable spaces. They satisfy simultaneous finite descent. The starting packet pair evaluates to the full weighted source vector. For the final pair, **if** an ambient vector has its evaluations, the projection of that vector to the target rank must give the component-index multiple of the shifted distribution on supported tests. No spectral realization is required in this hypothesis.

For each order greater than one, `Step` assumes a cuspidal induction partner, source multiplicity one and distinct pairings, target independence and the even orthogonal twist comparison when applicable. For every split isolating one negative copy there must be a target vector of the same determinant and two factors in the set with such a transfer.

Then every scalar is one and the ordinary stable derivative holds with that scalar. There is a single recursive set of scalar data providing Jacquet diagrams for all outer transfers using factors in the set, including those with unrestricted negative count.
