# Absolute comparison on the rational product

`PinnedLevi.GeometricTarget.absoluteFactor` evaluates the group factor at an actual rational point of the diagram locus. In the original coefficient at `leviPoint`, it cancels the reciprocal component index and the common scale, as in `SurvivingClasses.sourceFactor`. The coefficient formula and nonzero index give `absoluteFactor_eq` for every diagram at that point. The result is the adjoint factor times the source lift divided by the target lift. A complete row provides such a diagram and hence a nonzero value.

For a `PositionedDiagram.Matching` the map `phi` of `PinnedDiagramPairs` uses the exponential product and the surviving twist. `source_phi` identifies its rational Levi point with the moved representative in the family of classes. Indeed, `leviPoint_phi`, `incl_leviPhi` and `phi_pairEquiv` identify both images in the ambient space, and the inclusion is injective. Thus `absoluteFactor_phi` computes the factor at this product by `sourceFactor`.

`compare_phi` applies `CommonTwists.Refined.LeviData.compare_source` to this identification and restricts the ambient character to the Levi. For each fixed twist equipped with the stated comparison data it gives
\[
  \Delta(\gamma,\phi(y,X))\,\omega(a)
    =\kappa_y\,\Delta_y(\bar Y,a^{-1} X_{\rm SC}a).
\]
Here the character is evaluated on the ambient image of the transporter selected by the orbit representative. The Lie factor takes the same representative. The scalar `LeviData.κ` is fixed before choosing the ordinary class and representative. Its normalization is a separate calculation.
