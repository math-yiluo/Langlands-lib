# From the absolute group coefficient to the adjoint factor

`FullTorus.GroupFormula` is a presentation condition on the group coefficient. It specializes the product `mwAbsolute` from `AbsoluteTorusFactor` to the common torus of `CommonLeviProjection`, with the scale and component index from `UnramifiedCoefficient`. It asks for that presentation when a matching rational point is represented by a conjugated pinning. The pinning must be transported from the initial pinning, its point must be the corresponding conjugate, and its action must realize the given rational adjoint automorphism. The Weil datum and the root arguments stay fixed. This is an input about evaluation on the group side. It contains no equality with a Lie transfer factor.

With \(d\) the adjoint factor, \(s\) the scale and \(n\) the component index, the row formula is
\[
  s\,d\,\lambda_Z\,\lambda_1^{-1}n^{-1}.
\]
The group presentation gives the expression
\[
  s\,\Delta_{II}\left(\lambda_1^{-1}\lambda_Z
     \langle t,Z\rangle^{-1}\right)n^{-1}.
\]
`UnramifiedCoefficient.adjoint_of_formula` cancels \(n^{-1}\) using `index_spec` and cancels the units to identify \(d\) for every diagram at this pair.

`FullTorus.reads` applies this calculation to the pinning transported by the embedding of the upper group. `pinAt_transport` and `pinAt_point` give the transport and the conjugacy. `Projection.action` from `CommonAdjointProjection` identifies the rational action once the projected point is known. This proves `ClassDescent.ReadsPinned` under the stated group presentation condition.
