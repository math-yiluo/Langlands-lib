# The associated sheaf is constant on an open with a section of the torsor

The setting is that of `Langlands.Shimura.Coefficients.TopologicalTorsorOpenSections`.
`Y : Action X.LocalHomeomorphOver G` satisfies `FibresSimplyTransitive Y`, and its
structure map `Y.V → X` is surjective. `O` is an open of `X` and `M` is a `G`-module over
the commutative ring `R`. `s : C(O, Z)` is a continuous section of the projection from
`Z = Y.V ⨯ W` to the open `W` corresponding to `O`.

`topologicalAssociatedRestrictionConstantIso` is an isomorphism of sheaves of `R`-modules
on `O`. Its source is the restriction to `O` of the associated sheaf
`(constantAssociatedFunctor J Y).obj M`, transported to the ordinary open site of `X` by
`(opensSheafEquiv X _).inverse`. Its target is the constant sheaf on `O` with value
`M.V`.

## Construction

A smaller open `V` of `O` has image `k V` in `X` (here `k` is the functor of the open
embedding of `O`). The section `s` restricts to a section over `k V`. Its first
coordinate is `s` followed by the first projection, and its second coordinate is the
identity of `k V`. These restricted sections commute with the inclusions of smaller opens
by the product projection equations. On each `V`,
`topologicalAssociatedSectionsTrivialization` applied to the restricted section, followed
by the homeomorphism `V ≃ k V`, identifies the sections over `k V` with locally constant
functions `V → M.V`. Naturality in `V` is the restriction equation
`constantAssociatedSectionFunction_restrict`. This gives a natural isomorphism of the
underlying presheaves; it lifts to sheaves because the forgetful functor from sheaves to
presheaves is fully faithful. The final identification of locally constant functions with
the constant sheaf is `TopCat.constantModuleSheafIso`.

All auxiliary declarations of the construction are private.
