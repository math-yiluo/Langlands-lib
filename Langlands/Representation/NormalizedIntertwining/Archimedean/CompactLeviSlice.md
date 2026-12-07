# Compact Levi slices

A vector in archimedean block induction has a Levi slice at each element
of the ambient group. Evaluating all but one block coordinate gives a
vector in the remaining block space. The proof checks this on each
product generator of `leviProduct` and extends it by linearity.

At a compact element `k`, a right translate in the block by `a` is the
partial slice of the ambient right translate by `k⁻¹ a k`, using the
block diagonal embedding of `a`. The inducing multiplier is invariant
under the compact Levi translate because its determinant has norm one.
Consequently the block compact orbit lies in the linear image of the
ambient compact orbit span. The theorem `leviSliceFactor_mem_KFinite`
deduces finite dimensionality of the block orbit span.

These are consequences of the definitions of the block models and
compact pictures of archimedean parabolic induction in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`.
