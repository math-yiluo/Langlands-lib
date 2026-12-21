# The fixed space `a_G` of `Ad(θ)` in `a_M`

Module `Langlands.Stabilization.Conventions.LeviQuotient`, over the structure
`TwistedLeviSpaces` of `Langlands.Stabilization.Conventions.LeviDeterminant`.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, pp. 125–126; Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-2`), X.5.1, pp. 1205–1206.

## The definition

`TwistedLeviSpaces.fixedSpace S`: the image in `V` of the kernel of `Ad(θ) − 1` on
`S.center`, that is, the subspace of `a_{G⁰}` fixed by `Ad(θ)`, seen in `a_M`.

## Origin in the two sources

Arthur writes `a_G = a_{G⁰}^θ` for the fixed space of `Ad(θ)` in `a_{G⁰}` (§3.1, pp. 125–126).
Mœglin–Waldspurger write `G` for the group that Arthur calls `G⁰` and `G̃` for the twisted
space. Their `𝔞_G` is therefore Arthur's `a_{G⁰}`, and their `𝔞_{G̃}`, the space of the split
torus `A_{G̃}` in the `θ`-fixed part of the centre, is Arthur's `a_G`. In X.5.1 (p. 1205) the
discrete part carries `|det(u − 1)|_{𝔞_M/𝔞_G}|⁻¹` and, on p. 1206, the scalar
`|det(1 − θ)|_{𝔞_G/𝔞_{G̃}}|⁻¹`. `fixedSpace` is the subspace `a_G = 𝔞_{G̃}` by which the second
quotient is taken.

The space is defined in the linear-algebra model of `TwistedLeviSpaces`. In that model
`a_{G⁰}` is a subspace of `a_M` with a chosen complement `a_M^{G⁰}`. The module does not
construct these spaces from a reductive group.
