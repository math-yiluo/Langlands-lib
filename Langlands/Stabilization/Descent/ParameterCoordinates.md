# Coordinates of a twisted parameter relative to the geometric origin

`ParameterCoordinatesStatement` asks for a `Model A D` for each frame
`A` on the quasi-split chart and each twisted inner form `D` over a number
field. `Model.coords` makes this into `StableParameters.Coordinates`.
The types of torus points, Weyl elements, root indices and torus parameters
in these coordinates reduce to the types in the frame. The equations of
`Model` prescribe the values of the operations, including their values at
points without a rational representative.

## Twisted origins

Write T for the geometric torus points, θ for the pinned twist and Z for
`centre A`, the inverse image of the geometric centre in T. The inclusion
identifies Z with the centre by `A.geometric`. In the terminology of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), I.1.2, p. 4, the twisted centre is a torsor under Z/(1−θ)Z.
The chart origin trivializes this torsor geometrically. `differences` forms
the image of z ↦ z/θ(z) on Z in T and pulls it back to Z. `Origin` is
the quotient and `originAction` is translation by Z.

The map `present` sends (t,[z]) to the image of tz under `conorm`, the
projection to T/(1−θ)T. `onto` and `fibres` require surjectivity and
exactly the two identifications in the contracted product of vol. 2,
VII.1.1, p. 749. One may replace t by t u (s/θ(s)) and the origin by its
translate by u⁻¹ for u in Z and s in T. The kernel description in
`EndoscopicTorus.conorm_one_iff` explains the second torus factor.

## Two Galois actions

Write z(σ) for `D.z σ`. By VII.1.2, pp. 751–752, the geometric origin moves
by z(σ)⁻¹. Thus `origin_mk` sends [u] to [z(σ)⁻¹ σ(u)] in central
coordinates. `base_apply` sends m to `[z(σ)]⁻¹ σ(m)` on the coinvariant
torus, where `[z(σ)]` here means `A.T.centralTwist D σ`. `base_present`
requires this to agree with the action on the two factors. These are
permutation actions. The translation law is imposed after projection,
allowing the central defect of the chosen lifts before projection.

The Weyl group acts by its given automorphisms of the coinvariant torus.
The Galois action `gal` on the Weyl group is conjugation by the **linear**
quasi-split action `A.T.gal σ`. Compatibility with `base` reflects the
fact that Weyl elements fix the image of the centre. In particular the
fixed-point equation in `StableParameters.Pair` uses the inverse
translation on the argument of the Weyl element, corresponding to the
positive power of `[z(σ)]` on the right in `MW.Raw.fixes`.

## Roots and centralizers

VII.1.1, p. 749, gives both descriptions of W(μ). The absolute root
indices carry descended orbit sums. `norm_apply` evaluates the norm
character at the image of t. Type 3 is the condition `Long` on the
restriction. `reflects` specifies the folded operator on the whole torus.
`generated` uses the sign −1 for type 3 and 1 otherwise. `central_iff`
requires the resulting subgroup to be exactly the Weyl group obtained
from the connected centralizer for **every** torus representative of m.
`conjugate` gives transport of this subgroup by the ambient Weyl action.
These are requirements of the existence statement. A choice of positive
chambers is separate from the coordinates.
