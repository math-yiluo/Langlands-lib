# The comparison with no maximal move

This treats the empty inversion list in the nonarchimedean reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3, for a lift carrying the full parabolic and its radical. The ambient group can be any locally compact nonarchimedean group with the stated frame and Jacquet data.

`Conjugator.entry_left` uses the equivalence of quotients to show that the same-Levi quotient has a single point. For a probability measure the realized operator must be the pullback of left translation. Indeed, the integrand is constant, and uniqueness of the weak integral applies because the Levi is closed and the inducing action smooth.

`Conjugator.left_coefficient` compares the two Jacquet integrands on a common open region. The source cell is the pullback of the target cell with its given measure, and the two inducing functionals agree. Thus the coefficient is one on an accumulating set. Left translation by a representative in the compact subgroup preserves flatness, giving analytic target evaluations. The empty product in `WeylWeights.empty_scalar` makes the correction times the inverse normalizing factor equal to one on a punctured neighborhood of zero.

`framed_empty` specializes these calculations at the canonical normalized value. For `framed_empty_exceptional` the residual representative is the product of the original representative and the inverse of the source conjugator. `residualChange` proves that it transports the full parabolic and radical. `translate_left` checks that composing the residual left translation with the source translation and target alignment gives the original left translation. Specialization therefore uses the normalized self-lift and retains the source translation in the Whittaker equation.

Both results assume the frame with empty ordered list, the corresponding Jacquet continuations and overlap, probability realization of the selected unnormalized entry near zero off the center, and existence of the normalized value. No maximal coefficient input is required.
