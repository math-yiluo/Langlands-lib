# The geometric special fibre over the inertia fixed field

Let \(N\) be a Néron model over the valuation ring \(V\) of a nonarchimedean
local field \(K\). In a chosen separable closure of \(K\), write \(W\) for the
valuation ring of the inertia fixed field. The model
`NeronModel.inertiaFixedFieldBaseChange` is the pullback of \(N\) to \(W\).

`inertiaFixedFieldResidueClosureEquiv` compares the algebraic closures of the
two residue fields over the residue field of \(V\). The induced isomorphism
`inertiaFixedFieldResidueSpecIso` commutes with the maps to \(\operatorname{Spec} V\).
The proof of `inertiaFixedFieldSpecialSquare` checks this on rings using
compatibility of the local homomorphism with reduction. The square and
composition of pullbacks give `inertiaFixedFieldGeometricSpecialFibreIso`.

The inclusion of the geometric special identity component pulls back along
the same residue isomorphism and is transported to the new fibre by the
inverse of the comparison. The proof uses geometric connectedness of the
identity component of a smooth group scheme and the base-change property of
`IsRelativeIdentityComponent`. Applying `SplitSemiabelianPresentation.baseChange`
to the presentation of this component gives
`hasGeometricSemiabelianReduction_inertiaFixedFieldBaseChange`.
