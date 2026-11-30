# Ranges of tangent maps at infinity

Let \(F\) be a number field and \(j:H\to G\) a morphism of group schemes over
\(F\) with affine underlying schemes and given smooth relative dimensions.
Write \(dj\) for the real tangent map at the identities of the archimedean
point groups, and \(dj_{\mathbf C}\) for the scalar extension of its Lie map.

- `pointTangent_injective` and `extendLieHom_pointTangent_injective` give
  injectivity of \(dj\) and \(dj_{\mathbf C}\) when the underlying morphism
  over \(\operatorname{Spec} F\) is a monomorphism.
- `mem_span_curveTangents_iff_mem_range` identifies the real span of
  velocities at the identity of smooth curves in the image of \(H(F_\infty)\)
  with the range of \(dj\), when the underlying scheme morphism is a closed
  immersion.
- `range_extendLieHom_pointTangent` identifies the range of
  \(dj_{\mathbf C}\) for the same closed immersion with the complex span of
  \(1\otimes X\) for those velocities \(X\).

The comparison `tangentKernel_pointTangent` carries \(dj\) to the map of
identity kernels on dual-number points over \(F_\infty\). Injectivity in the
monomorphism case follows from injectivity of this algebraic map and of the
tangent comparison. Flatness of \(\mathbf C\) over \(\mathbf R\) preserves
injectivity under scalar extension.

For a closed immersion, `mem_span_curveTangents_iff` identifies membership
in the real span with membership of the associated dual-number vector in the
algebraic range. Surjectivity of `tangentKernel` for \(H\) lifts a preimage
vector to a real tangent direction, and injectivity for \(G\) shows that its
image under \(dj\) is the original direction. The converse uses naturality
on an element of the range. Finally, the range of a linear map after scalar
extension is the scalar extension of the range, and extension of the real
span is the complex span of the extended generators.
