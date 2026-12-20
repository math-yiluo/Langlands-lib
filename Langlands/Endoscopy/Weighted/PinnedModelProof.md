# Descent of the integral action in a pinned chart

`pinnedModel` proves [`PinnedModelStatement`](PinnedModel.md), the integral and Galois
calculations for the trivialization in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §2, p. 122 and §4.2, p. 142.

An integral point gives an inner automorphism of the model. Base change
and the generic isomorphism identify its generic fibre with the inner
automorphism of the corresponding rational point. Over the valuation ring
of $E$, cancel the inner automorphism of $t$ from the extension of $\tau$.
The result extends $\beta_E$. The valuation ring extension is faithfully
flat, so `IntegralModel.Iso.descendFromCoefficients` descends this
isomorphism with prescribed generic fibre $\beta$. For a point of the
twisted unit its chart coordinate is integral. Composing with the inner
automorphism of this coordinate gives the desired extension, and the
formula for the action follows from the left translation law.

On $E$-points both $\tau$ and $\beta$ commute with Galois conjugation.
Applying $\sigma$ to $\tau=\operatorname{Int}(t)\beta$ shows that
$\sigma(t)t^{-1}$ commutes with the image of $\tau$. Surjectivity makes
this element central. The power bound on it remains an explicit hypothesis
of the last implication.

Take the integral subgroup over $E$ as the subgroup in `HasChartSubgroup`.
It contains $t$ and is preserved by the extension of $\tau$. Its inverse
image is the original integral subgroup by descent of integral points,
since the valuation on $E$ extends the one on $F$. Naturality of point
extension and of Galois conjugation gives the two intertwining equations
of `IsPinnedChart`.
