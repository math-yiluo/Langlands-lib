# Absolute product at the moved rational class

`CommonTwists.Refined.LeviData.absoluteProduct` specializes `mwAbsolute` of `AbsoluteTorusFactor` to the group argument of one class. It uses the convention of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.6.3 (13), with the discriminant omitted.

`geometricTransporter` selects a witness of `Projection.pinning_point`. `endpoint` records its action on the initial upper Lie point, and `classPin_point` identifies the point of the transported pinning with the projection of the moved group argument. `sourceFactor_absolute` applies `LeviData.pin` there and uses `sourceFactor_eq` to remove the row scale and the reciprocal component index. Rearranging the units gives the explicit root product times the inverse endoscopic lift, the twisted lift and the inverse pairing, all evaluated at this pair.

For the change in the explicit factor in Waldspurger's *Errata*, §2, `correctedProduct` uses `correctedAbsolute` from `DiagramErrata`. It keeps both cochains and both lifts fixed. Write \(C\) for the product of the values \(\chi_\alpha(2)\) on the type 3 indices of this torus. Then `product_eq` and `absoluteProduct_eq` give
\[
 \Delta_{\rm MW}
 = C\,\Delta_{\rm corrected}
 = \Delta_{II,\rm corrected}\,C\,
   \lambda_1^{-1}\lambda_Z\langle t,Z\rangle^{-1}.
\]
The same \(C\) works for every rational class of the twist. `corrected_iff` shows that changing the explicit term alone leaves the full complex transfer factor unchanged exactly when \(C=1\). The calculation retains \(C\) for general tame root characters.
