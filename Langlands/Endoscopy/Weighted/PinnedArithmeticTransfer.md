# Absolute comparison at surviving diagram points

This is a conditional comparison for Waldspurger §5.4 (5)–(6), pp. 154–155, in the normalization of Mœglin–Waldspurger I.6.3 (13), p. 164. The comparison uses the group factor with the common scale and reciprocal component index removed. The discriminant factor is outside the product.

## The diagram point and the general comparison

Fix a hyperspecial row, a family of surviving classes and an exponential position with full transfer data for a twist. `HyperspecialRow.productPoint` takes the geometric image of the conjugated rational Levi source. A diagram at that source gives a regular fibre. The two rationality tests and the geometric pair give a diagram joining these points. Injectivity recovers the original rational Levi coordinate. Thus `absolute` identifies the absolute factor with `sourceFactor` there.

`absolute_product` evaluates this factor as the pinned Mœglin–Waldspurger product with both extensions. `absolute_comparison` moves the original weighted coefficient to that point and uses the comparison for the full transfer. The factor times the ambient character of the refinement transporter equals the twist multiplier times the Lie factor. The multiplier comes from the initial pair and is independent of the class and refined orbit. The Lie factor uses the inverse translate selected by the transporter.

## Evaluation of the multiplier

`ArithmeticReduction` requires a reduction of the ambient Levi pinning and arithmetic pinning data on the resulting covering Levi. Its `scalar` is the exponential of the continuous Galois local invariant of the reference words. Restriction and the pinned comparison give the inverse scalar for the relative constant. The source level condition, evaluation at the torsion origin and equality of the hyperspecial lifts on the row give the same inverse scalar for the actual multiplier.

`Calibrated` requires either an integral reference for these words or a comparison of the based frames and periods with a second pinning having an integral reference. The two cases give scalar one by integral evaluation and its invariance under transport. Consequently `one` and `normalized` give multiplier one and the normalized comparison. `summand` pairs this identity with the equality of the integral presentation's point and the image of the very same shifted Lie point.

## Type 3

`absolute_corrected` and `corrected` retain the type 3 correction multiplying the corrected product with unchanged lifts, in the convention of `DiagramErrata` for Waldspurger's Errata §2. `correction_iff` cancels the nonzero corrected product and character. Omitting the correction gives the same comparison exactly when the correction is one. `corrected_of_unramified` applies the unit test for unramified doubled roots.

The results apply to each surviving class and refined orbit with the specified data. Existence of the full transfer, reduction, arithmetic duality and integral calibration for arbitrary input diagrams is not proved here.
