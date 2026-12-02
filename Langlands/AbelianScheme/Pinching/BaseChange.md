# The function equalizer after base change over a field

`NodalNormalization.isPinching` preserves the function equalizer of
`NodalNormalization` under base change to any \(k\)-scheme \(T\).
It uses the fact that tensoring over a field preserves the equalizer
of the finitely many component and branch maps, implemented by
coefficient expansion as follows.

On the product of affine opens \(V\subseteq X\), \(W\subseteq T\),
the section rings are tensor products over \(k\). The preimages in
the components are products of the affine opens \(\nu_i^{-1}(V)\)
with \(W\), using finiteness of \(\nu_i\). The node preimages are
products over \(k\) with the corresponding open of \(\operatorname{Spec} k\),
which can be empty. Choose one \(k\)-basis of \(\Gamma(W,\mathcal O_T)\)
for all these tensor products. Each section is then represented by a
finitely supported family of coefficients in the section ring on the
first factor. Pullback to components and evaluation at the branches
act on the first factor and leave the basis elements unchanged.

Thus agreement at the base-changed branches is exactly agreement for
each coefficient at the original branches. Apply
`isPinching_overField` to each coefficient. The descended coefficients
vanish outside the union of the supports on the components by
injectivity over \(V\), so they define a section on the product.
The same coefficient argument proves uniqueness. This gives
`isPinchingOn_rectangle`.

These affine products cover \(X\times_k T\). Basic opens inside them
give the required neighborhood of a point in any open. Localization
and the sheaf condition give `isPinching` on all opens.
[Localization and gluing](Equalizer.md)
