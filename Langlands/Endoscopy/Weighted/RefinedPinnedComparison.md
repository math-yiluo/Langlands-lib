# Refined comparison with a change of base value

This is the transfer identity at the refined points of Waldspurger §5.4 in the presence of [matched expansion data](MatchedExpansion.md) and [pinned coordinates](RamifiedRefinement.md). It uses the group character restriction and neutral conjugacy, and assumes there is at least one Levi face. The refined orbit factor can be transported to another pinned orbit with a different base value.

`ClassDescent.evaluate` assigns to each integral, on every face, the factor of the corresponding refined index of one twist. All points, measures, scalars of the integral rows, class bijections and embeddings are unchanged. The twist multiplier argument is used at the specified twist. `MatchedExpansion.at_refinement` applies the matched comparison to this evaluation with the original Lie orbit factor. The inverse class bijection cancels the forward bijection, leaving an equality independent of the face and the factors previously attached to the integrals.

Write $d_0$ for the matched Lie orbit factor and $d$ for the pinned factor. The hypotheses on their [transport](OrbitTransport.md) require pullback of the character on cohomology and compatibility of the map on vectors with rational extension of the pinned coordinates. Let $b_0,b$ be the respective nonzero base values. `pinnedScalar` is

$$\kappa_y = \operatorname{scalar}(y)\,b_0/b.$$

It is independent of both the rational vector and the refining transporter. For each refined point the matching data supply a geometric transporter from the base. Applying `Transport.factor_mul` to it gives $d\,b_0=d_0\,b$ at corresponding vectors. `pinned_comparison` substitutes this equality into the comparison at the refined orbit. The result is the group factor times the character of the refining transporter, equal to $\kappa_y$ times the pinned factor at the inverse conjugate appearing in the integral. `comparison` packages it for the cancellation argument when the descent constant is `pinnedScalar`.

`normalized_pinned` assumes the target and source coset conditions, the integral and root conditions of the [Frobenius test](MatchedPinning.md), and equality of the two base values. The test gives the relative constant one. The coset and character conditions then give the matched scalar one, and the base values cancel. Thus the refined identity in these coordinates has multiplier one. The result leaves verification of the hypotheses for particular diagram data separate.
