# The epimorphism of component sheaves on the regular base

`RegularPicardExtensionStatement` describes the epimorphism in the
opening of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.5, p. 98, together with its expression in the quotients of
Corollary 5.5.4, p. 99.

Use the hypotheses of `RegularPicardSheavesStatement`. In particular
the field is algebraically closed, the curve is smooth, proper and
geometrically connected of relative dimension one, and the parameter
scheme is locally of finite type. The toral map is surjective and
étale over the regular locus, and the scheme of frames is étale over
the curve. The smooth affine commutative group \(J\) has geometrically
connected fibres on the regular locus. The inclusion \(i:J'\to J\)
exhibits its relative identity component, with \(J'\) smooth.
Assume `MarkedPicardModels` for all rational marks, with the same root
datum, finite group action and dual character conditions as in
`RegularPicardSheaves`. In addition, applying \(i\) preserves character
values under the two regular torus charts at each mark.

For any realizations \(F',F\) of the two Picard component sheaves on
the generically regular base, a unique morphism \(g:F'\to F\)
satisfies `IsExtension`. It acts on the values of every section at
every geometric lift by homomorphisms given by extension of structure
group on the individual curves. As in `IsPicardExtensionMap`, every
geometric source torsor admits an extension and every equivariant map
along the specialized inclusion gives the required component class.

This morphism is an epimorphism. For each mark there are isomorphisms
\(j',j\) of the restrictions with the neutral and full cocharacter
quotients, respecting geometric class values and cocharacter labels
(`IsChartIso`). If \(q',q\) denote the projections from the constant
lattice sheaf, then on this pointed chart
\[
  j\circ (g|_{\mathrm{chart}})\circ (j')^{-1}\circ q' = q .
\]
The description uses extension on geometric curves and does not
require affineness of \(J'\) over the entire coefficient space.
