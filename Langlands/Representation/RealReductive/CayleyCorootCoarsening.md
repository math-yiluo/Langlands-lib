# Isolating real coroots

Suppose the split component of $S$ is the split part of a Cartan $\mathfrak h$. `splitInCartan` is its inclusion and `splitRestriction` takes the real part of a form after restriction. For a family of forms $\alpha_i$ on $\mathfrak h$, `S.IsCorootCoarsening hS α P` says that $\mathfrak a_P$ lies in $\mathfrak a_S$ and is exactly the common kernel of the split restrictions there.

Given a real Cartan root triple for each form, `exists_corootCoarsening` produces such a $P$. The positive vector of a triple is a nonzero restricted weight vector by the bracket relations, and the coroot evaluates to two under the restricted weight. This verifies the hypotheses of `exists_coarseningAt_of_roots`.

`traceForm_coroot_eq_zero_iff` evaluates the trace pairing using `traceForm_commutator_dagger` on the positive vector. Positivity of the dagger pairing gives the same kernel as the split restriction. Consequently `IsCorootCoarsening.splitPart_eq_span` identifies the inner split part with the span of the coroots, and `innerParameter_eq_zero` shows that an exponent vanishing on the coroots restricts to zero in that stage.

If the Cartan is theta stable and the roots are real and pairwise strongly orthogonal, `cuspidal_and_finrank` proves that $P$ is cuspidal and that the relative split rank is the number of roots. Indeed `exists_iteratedInverseCayleyCartan` gives a transformed Cartan whose split part is the same common kernel and whose split rank has dropped by that number. Its compact part gives a Cartan in the zero Levi by `isCartanSubalgebra_zeroLevi_compactPart`. The rank formula follows from `finrank_zeroLeviParabolic_splitPart`.
