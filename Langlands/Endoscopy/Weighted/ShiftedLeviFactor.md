# Absolute factor comparison on a shifted Levi row

Fix a `LeviReading` of one shifted exponential row. The ambient inclusion is \(G\to G_0\), where \(G\) is the Levi in which the source exponential lives. The preimage in the derived cover of \(G_0\) carries the transported pinning.

The unit `κ` is the ratio of the absolute group and Lie factors at the initial product. In particular it is independent of both the ordinary class \(x\) and its refinement \(a\). By `scalar`, its complex value is the relative constant times the source lift divided by the target lift. This follows by applying the kernel character restriction to `MatchedPinning.multiplier_eq`.

`product` uses the class pinning given by `pinning_point`. The diagram formula for `sourceFactor` and the two extension identities give `source_product`, which identifies the original moved coefficient with this Mœglin–Waldspurger product. `corrected` expresses it as the corrected absolute product times the type three multiplier of the row. The proof cancels the denominator in `correctedAbsolute` and imposes no triviality condition on the doubled root characters.

`compare_source` gives
\[
  \Delta(\gamma,\phi(y,x))\,\omega(a)
  = \kappa_y\,\Delta_y(\bar Y,a^{-1}X_{\mathrm{SC}}a)
\]
in the coordinates of the row. Here the left factor is `S.sourceFactor` at the original rational source, with component divisor and common scale removed. The proof applies `OrbitEmbedding.compare_refinement` to the transporter used to construct `product`. The source extension is trivial on the quotient of exponentials by `SourceParameter.multiplier`. The identity `LeviReading.weight` then evaluates the lower weight on the very transporter used by `scOrbitPoint` in the Lie integral.

For an ambient character restricting to the given weight, `move` derives the move to the rational source under the neutral conjugacy condition. As in `ClassDescent.moved_value`, conjugation supplies the character and the component index is computed from the connected centralizer. Both this index and the common scale cancel. This argument does not require a refinement at any other twist. Combining the move with `compare_source` gives `compare` on the labels of the group sum.
