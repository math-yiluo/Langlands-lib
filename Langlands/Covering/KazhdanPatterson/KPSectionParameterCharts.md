# Relative archimedean coordinates on Kazhdan–Patterson sections

`kpRelativeArchimedeanCoordinate` records the archimedean matrix component of \(a^{-1}b\) for two points of the adelic cover. For \(b\) near \(a\), a lift of this coordinate accounts for the archimedean displacement. The remaining right factor has trivial archimedean component and lies in any prescribed neighborhood of the identity after shrinking the neighborhood of \(a\).

A smooth section at a point in the lifted chart has a smooth archimedean slice there. Translating this slice by the inverse of the chart coordinate gives a smooth group function whose matrix expression agrees with the lifted chart evaluation near that matrix. The enveloping action commutes with the left translation, so the same function computes the derivative of the section there.

For a family of sections with a common finite level, smooth dependence in the lifted charts implies smooth dependence of every compact enveloping coordinate in its supremum norm. The derivative models from `ArchimedeanParameterEnvelopingModels` give smooth local evaluations in the relative archimedean coordinate. The right covariance of the enveloping derivative removes the remaining finite factor. `CompactParameterLocalModels` then gives smoothness in the supremum norm.
