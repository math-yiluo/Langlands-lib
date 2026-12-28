# Comparison on the covers of a positioned diagram

`PinnedLevi.GeometricTarget.PositionedDiagram.Matching.leviData` assembles the comparison of `CommonLeviFactor` at one surviving twist. It uses the original Levi face, the integral alignment, and the centralizer covers of the chosen matching.

`placed` keeps these data together. In `initialSplit` the Borel of the barred charts gives the alignment of the lower inclusion with the large centralizer. The aligned cover construction in `CommonCoverExponential` then gives the initial exponential splitting for any refinement of these same twists. `levi_character` uses the ambient twist of the row realization to express restriction of the weight in the rational Levi coordinates.

For the chosen torus placement and matching in the preimage Levi, `fullTorus` uses the lift from this centralizer cover to the ambient simply connected cover. The identification of the ambient character with the character of the Weil datum, together with `levi_character`, gives agreement of weights. The two origin values come from `HyperspecialLifts`. Compatibility at the initial point gives the adjoint projection by `CommonAdjointProjection`. The group formula for conjugated pinnings supplies the adjoint evaluation by `CommonAdjointEvaluation`.

With the root norms, `relative_phi` applies `compare_phi` and `scalar_relative` to these data. It gives
\[
 \Delta(\gamma,\phi(y,X))\,\omega(a)
 = c_y\,\Delta_y(\bar Y,a^{-1}X_{\mathrm{SC}}a)
\]
where \(c_y\) is the relative constant of the pinning on the preimage Levi. The same orbit representative determines the transporter and the Lie argument. The result still requires the torus matching and root conditions, the parameter of the source character, the stated group and character identifications, and the hyperspecial lift data. Evaluation of the relative constant is a separate step.
