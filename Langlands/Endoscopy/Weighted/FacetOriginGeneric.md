# Generic identification of the model at the origin

For `T : OriginMatrices C S`, `T.Realization` is the type of neutral
representations of the first Chevalley datum over the valuation ring of
the separable closure. Given such a representation `M`, `T.model M` uses
its reductive group. Its generic isomorphism first inverts `M.fieldIso`
to reach the chosen Chevalley group, then applies the pinned isomorphism
and conjugates by the section associated to `C.g`. Smoothness gives the
flatness and local finite type conditions of `IntegralModel`.

`exists_descended` constructs a realization with reductive descent by
applying `nonempty_neutralRepresentation` over the local field's integers
and using [`extend`](../../GroupScheme/ChevalleyIntegral/NeutralFibres.md).
The resulting group is the pullback of the original reductive group by
construction.

`genericPoint` accepts a point **before** conjugation. It pulls it back
through the pinning and uses `M.points` to obtain a coefficient point on
`M.N`. The matrix formula follows from `points_matrix`. The section formula
`integralPointMap_eq` cancels these comparisons against the generic
isomorphism and evaluates the inner automorphism. The constant point of
the conjugating section is identified using `sectionsCoeffEquiv`.

`genericTangent` takes a tangent in chart coordinates, so it first applies
the adjoint action of `C.g` inverse. It then undoes base change and the
pinned comparison and uses `M.tangents`. The matrix is `T.X` by
`tangents_matrix`. To prove `genericVector_eq`, expand the Lie map of
the model and cancel the inverse comparisons. The differential of the
inner automorphism is the adjoint action, which commutes with base change
and cancels the initial inverse action.
