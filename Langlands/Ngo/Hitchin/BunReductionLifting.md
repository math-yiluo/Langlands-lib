# Lifting a reduction of structure group on a curve

`Langlands.Ngo.Hitchin.BunReductionLiftingStatement` states an
infinitesimal lifting property for a smooth surjective homomorphism
`i` of smooth affine group schemes `J → K` over a proper smooth curve
`X` over a field `k`. Commutativity is unnecessary for this formulation.

Let `S = Spec C` be any affine `k`-scheme and let `q` be the inclusion
of `S₀ = Spec (C / I)` for a square-zero ideal `I`. Fix a `K`-bundle `Q`
over `S`. A reduction on `S₀` consists of a `J`-bundle `P₀` and an
`i`-equivariant map `a₀` into the restriction of `Q`. The conclusion asks
for a `J`-bundle `P` on the curve over `S`, an `i`-equivariant map `a`
into `Q`, and an isomorphism `e` from `P₀` to the restriction of `P`.
The morphism `e` is a bundle isomorphism by the groupoid structure.
The required equality on total spaces says that the two maps from `P₀`
into `Q` agree. On one side use `e`, the projection to `P` and `a`.
On the other use `a₀` and the projection to `Q`. This records the
specified identification with the given target after reduction.

## Origin and use

The assertion isolates the deformation argument for the morphism of
bundle stacks in `ExtensionPresentationStatement`. The infinitesimal
kernel acts through the Lie algebra of the smooth kernel of `i`, twisted
by `P₀` for the conjugation action and tensored with the square-zero
ideal pulled back from `S₀`. The obstruction to gluing local lifts
belongs in degree two for this quasi-coherent module. The curve over an
affine scheme has cohomological dimension at most one for such modules.
Equivalently one can cover the curve by two affine opens, lift the
reductions on each and lift their comparison on the affine intersection.
There is then no further compatibility on three distinct opens.

This statement is independent of the choice or existence of a scheme
atlas. It assumes neither lifting on geometric fibres nor a presentation
of either stack. It concerns lifting an existing reduction across a
specified thickening. This module states the property without proving it.
