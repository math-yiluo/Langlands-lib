# Descending frame cocycles

`exists_cocycle_pullback_iso` constructs a unit cocycle on an open cover
`T a` of a scheme `Y`. Its inputs are a finite family of morphisms
`ν i : Z i ⟶ Y`, a module sheaf `N i` on each `Z i`, and a frame of `N i`
over each `ν i ⁻¹ᵁ T a`. Distinct members of the cover must overlap inside
an open `Y₀` on which sections descend. More precisely, for every
`W ≤ Y₀` the map from `Γ(Y, W)` to the product of the rings
`Γ(Z i, ν i ⁻¹ᵁ W)` must be bijective.

On each `Z i`, `frameCocycle` gives the transition units from the chosen
frames. On the overlap of distinct members of the cover, lift both the
family of transition units and the family of their inverses by
surjectivity. Their lifts multiply to `1` by injectivity, so the lifted
transition is a unit. On a diagonal overlap the transition is `1`, in
agreement with the coefficient of a frame relative to itself.
[Transition units of frames](../../AlgebraicGeometry/Picard/CocycleLineBundleFrame.md)

A triple intersection with at least two distinct indices lies in `Y₀`.
Injectivity there reduces the cocycle identity to the identities for the
frame cocycles. On a triple with all three indices equal the identity
follows from the diagonal convention.

The resulting cocycle pulls back to the frame cocycle on each `Z i`.
The proof uses `pullbackIso` to identify the pullback of the glued module
with the gluing of that frame cocycle, then the inverse of `frameIso` to
identify the latter module with `N i`. This gives the asserted isomorphism
on each component. [Pullback of cocycle gluing](../../AlgebraicGeometry/Picard/CocycleLineBundlePullback.md)
