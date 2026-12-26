# Picard components via connected families of reductions

For the comparison of smooth connected models on a curve in Ngô §§4.10
and 5.5, one can work directly with the definition of Picard components by
chains of connected families. This argument adapts the method of
`NeutralReduction` to one connected parameter scheme of reductions.

For a family of target torsors, `ConnectedReductions` specifies a connected
family of source torsors. It must contain a reduction of every rational
fibre and realize each such reduction up to isomorphism of the source
torsor. The two requirements only concern rational fibres.
`ConnectedReductions.of_smooth` gives these data when the family of
reductions is already exhaustive and its parameter scheme is smooth with
geometrically connected fibres over the connected test. Such a scheme is
connected because the projection is open. Over an algebraically closed
field the projection lifts rational points by local finite type and
surjectivity. Specializing the given equivariant map and identifying the
iterated pullback with the fibre gives the required reduction.

`ConnectedReductions.bijective` assumes that such data exist for every
connected test. All reductions of any rational fibre then give a single
component, independent of the parameter. Isomorphisms preserve the set of
reduction classes by composition. Induction along the defining equivalence
relation on torsors therefore shows that the set depends only on the
target component. Applying the hypothesis over the ground field makes
each set a singleton. This proves surjectivity. For injectivity extend
representatives of two source components with equal images. Their
components belong to the same singleton, so they agree.
