# Zariski-local lifting from the normalization

`Langlands.AbelianScheme.nodalPicardLocalLift` proves
`Langlands.AbelianScheme.NodalPicardLocalLiftStatement`. For a point `t` of
`T` and line bundle classes `L i` on the `C i ×_k T`, the proof constructs
an open `U` of `T` containing `t` and a line bundle class on `X ×_k U`
whose pullback to each `C i ×_k U` equals the restriction of `L i`.
[Statement and mathematical background](NodalPicardLocalLiftStatement.md)

The base-changed normalization maps are finite. At every point `y` of
`X ×_k T`, choose an open neighbourhood `W y` on whose inverse images
the invertible modules representing the `L i` have simultaneous frames.
[Frames near finite fibres](NodalPicardLocalLift/SemilocalFrames.md)

For each distinct node point `x` choose a rational section with image
`x`, and write `σₓ` for its base change to `T`. Define `U` as the finite
intersection of the inverse images `σₓ ⁻¹ᵁ W (σₓ t)`. Each inverse image
contains `t`. On `X ×_k U`, use one cover member for each `x`, obtained
from `W (σₓ t)` by pulling back and removing the inverse images of the
other node points. Every point over `x` lies on the section over `U`,
hence belongs to that member. For each point away from the nodes, the
cover also uses its chosen frame neighbourhood pulled back to `X ×_k U`
and intersected with the inverse image of the complement of the nodes.
Distinct cover members therefore meet only over that complement.
[The node points and base-changed sections](NodalPicardLocalLift/NodeFreeLocus.md)

Pull back the frames to `C i ×_k U` and restrict them over each member of
the cover. The product bijection of section rings away from the nodes
allows `exists_cocycle_pullback_iso` to descend their transition units.
The glued module is locally free of rank one, hence invertible, and its
pullbacks are isomorphic to the restricted modules representing the
`L i`. The proof takes its class with `Scheme.Pic.mk` and uses the
pullback isomorphisms to establish the required equalities in `Scheme.Pic`.
[Descent of frame cocycles](NodalPicardLocalLift/CocycleDescent.md)
