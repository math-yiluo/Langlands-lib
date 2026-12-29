# Proper packets from section tests and finite samples

This module combines the residual and simultaneous flip calculations for the local character identities of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.6 and 1.10. The split into two cases and the finite tests are consequences of the presentation and trace model in the `Proper` modules.

## Descent data

At a non-tempered key $x$, `ProperDescent` assumes `PairRemoval`, `Presents` and injectivity of conjugate duality. The remaining data refer to the specified parabolic models, operators and transfers.

* `PrincipalReduction` supplies an origin chart with `PrincipalRows` for one positive presentation. These rows relate the twisted induction cycle and the ordinary residual slices.
* For each representative $s$ padded in the component quotient of **some** single-block presentation, `OrderedReduction` supplies a positive presentation, a lift $t$ of the class to its residual group, and an origin chart. Each supported matching pair must give a joint vector in `orderedSpan` at $s,t$. The presentation used to verify this may depend on $s$ and may have several blocks. The upper embedding and its two twisted factors stay those chosen at $s$.
* For each $s$ with `SimpleSides`, assume `OverlapGeometry` from `ProperReflection`.

The charts carry the topological hypotheses needed for contraction. `FlipSamples` at a fixed reference presentation $p$ asks for a `FlipBasis` satisfying the weighted identity for each $s$ with simple sides. `ProperSamples` bounds the number of selected overlap pairs at each such $s$ by one plus the size of the residual support of $p$, and by that size if the tests hold.

## Transfer and packet existence

Assume a common `ProperModel` for $Q$, ECR1 and ECR2 for the table at smaller keys and the ordinary induction trace formula. The residual groups of all positive presentations have strictly smaller degree. Thus `OrderedReduction.run` can use the residual ECR2 in `ProperModel.ordered`. By `SimpleSides.iff_no_single` this treats exactly the complement of the simple-sides case. There `ProperModel.flip_iff` uses the two smaller principal identities and `FlipBasis.tests_iff` detects the equality on a finite sample. This proves `ProperDescent.ordered_iff`. Necessity only needs the simple-sides calculation and existence of a basis.

With the twisted induction trace formula as well, `PrincipalReduction.run` applies `ProperModel.principal` with the smaller principal identity. Using `ProperModel.transfer_iff` now gives `ProperDescent.transfer_iff`, replacing the entire transfer condition on a section by `FlipSamples` at the same positive reference.

Finally `LocalSystem.proper_samples` specializes to a p-adic field under the ordered and reflection assumptions, pure and smaller ranges, tower strings and proper charts of `LocalSystem.proper_criterion`, together with the descent and trace hypotheses above. Smaller `WordPacket` results supply both lower character identities. The section levels first give a common model, so the transfer equivalence applies. Existence of a `ProperPacket` for that section is therefore equivalent to `SectionLevels` and `FlipSamples`. This is a conditional criterion. The section tests still run over positive presentations, the descent data include matching and span conditions on full test spaces, and the selected finite bases require spanning proofs.
