# Hyperspecial normalization at the ordinary origins

This comparison connects the hyperspecial normalization in the descent of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.3–5.4, with the inverted parameter in §6.3. The type three correction is the one computed in `DiagramErrata` and `PinnedAbsoluteProduct`.

For a full matching, `KostantFaces` includes the Levi pinning reduction, a realization on the reference bundle, the face spaces, the ordinary origins, geometric lattices and labels for the **inverse** dual parameter. Each contributing face carries Kostant data and root denominators at its chosen origin.

Given a `HyperspecialRow`, `barred` uses its level comparison in `calibration`. On each nonzero face the Kostant calculation supplies the equality of lifts required by `BarredFaces`. The hypotheses on the target come through the positioned matching and hyperspecial lifts. There is no additional integrality condition on the whole regular argument.

`coefficient` proves that the resulting barred coefficient at the matched label is exactly the covering Lie factor. Indeed, `BarredFaces.factor` gives the combined coefficient, and `multiplier_one` eliminates its scalar. For the original representative \(x\) and transporter \(a\) of the chosen refinement, `corrected` identifies that same coefficient with

\[
 \Delta_{\rm corrected}(x)\,C_3\,\omega(a).
\]

Here \(C_3\) is the product of the character values at \(2\) on doubled rows. `corrected_of_unramified` removes it under `UnramifiedDoubled`. The inverse in the labels and the type three correction enter separate steps of the calculation.

`FullTwists.Hyperspecial` uses one hyperspecial row for all twists, these geometric data at each twist and standard vertex charts on the corresponding faces. `compared` constructs the ordinary comparison, and `transferred` applies its volume formula to the original group measures. Existence of the geometric data and charts remains a hypothesis.
