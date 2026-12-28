# Type 3 correction at the rational product

For a positioned matching with `LeviData`, `mw_phi` identifies the absolute group factor at the actual rational product with `absoluteProduct` of `CommonAbsoluteProduct`. It uses `absoluteFactor_phi` to pass to the moved class and `sourceFactor_absolute` to evaluate the two lifts and the pinning at that class.

Combining this with the correction in `DiagramErrata`, `corrected_phi` and `corrected_compare` give
\[
\begin{aligned}
 \Delta(\gamma,\phi(y,X)) &= \Delta_{\mathrm{corrected}}(\gamma,\phi(y,X))\, C,\\
 \Delta_{\mathrm{corrected}}(\gamma,\phi(y,X))\, C\,\omega(a)
   &= \kappa_y\,\Delta_y(\bar Y,a^{-1}X_{\mathrm{SC}}a).
\end{aligned}
\]
Here \(C\) is the product of the character values at \(2\) on the doubled rows. The corrected term uses the same cochains and lifts as the original product. `corrected_phi_iff` shows that the corrected term alone gives the original complex factor exactly when \(C=1\).

`MatchedRoots.UnramifiedDoubled` requires triviality on units only for characters of doubled rows. `typeThree_eq_one` proves that this suffices. The splitting field bound supplied by the torus exponential gives \(\lVert p\rVert<1\) in each root field, and the odd residue characteristic in `MatchedRoots` gives \(\lVert 2\rVert=1\). Each doubled row therefore contributes one, and the other rows have correction one by definition. `corrected_phi_of_unramified` applies this test to the group factor. No such unit condition is used in the displayed comparison.
