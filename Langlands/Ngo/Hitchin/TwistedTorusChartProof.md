# Descent of the regular torus chart along the twisting line

`Langlands.Ngo.Hitchin.twistedTorusChart` proves
[`TwistedTorusChartStatement`](TwistedTorusChart.md). This is the descent step
for the identification of the regular centralizer with the fixed torus in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.10 and 5.5.
The untwisted chart `H`, its invariance under simultaneous dilation and its
law for constant Weyl and outer changes of frame are hypotheses.

## Evaluation in a line frame

Write $C_D$ for the twisted coefficient scheme and $J_D$ for the twisted
commutative group over it. Fix a test $V$ over $C_D$ and a regular frame
$F$ consisting of a toral lift and an outer frame. If the twisting line
has a frame $e$ on $V$, the proposed evaluation is

$$
 g \longmapsto H_{F_e}\bigl(\operatorname{coord}_e(g)\bigr),
 \qquad F_e=\operatorname{untwist}(F,e).
$$

`coord_bijective` proves that the homomorphism `GroupDilation.coord` at
the identity of the test is bijective. Its underlying map is the chart of
the twisted total space, which gives injectivity. For surjectivity, take a
point over the untwisted coefficient and apply the inverse total-space
chart. Equivariance of the projection, via `Dilation.Equivariant.map_chart`,
shows that its projection has the correct coordinate. Injectivity of the
base chart then gives a section over the prescribed twisted coefficient.
Composing with `H.ev` gives the multiplicative equivalence `framed`.

Changing $e$ to $e'$ scales the coefficient, the toral lift and the group
point by the same unit `e.ratio e'`. The outer frame stays fixed. Thus
`H.RespectsDilation` gives `framed_change`. For any map $V'\to V$,
`framed_natural` first replaces the chosen line frame on $V'$ by the
restriction of $e$. Naturality of the two charts for the toral and group
coordinates and `H.natural` then give pullback of every character value.

## Gluing the equivalences

`RelativeMultiplicativeType.pointsEquiv` identifies
$\operatorname{Hom}(M,\Gamma(V,\mathcal O_V)^\times)$ with the points
of the diagonalizable group of $M$ over $C_D$. This lets `localMap` treat
all the character values as one morphism. The pullback composition
isomorphism converts a frame of the line pulled back to $C_D$ into a
frame of the original line on the same test over the curve.

For each $g\in J_D(V)$, restrict $F$ and $g$ along every map $U\to V$
carrying a line frame on $U$. The local images form a compatible family
by `localMap_natural`. The sieve of such maps contains an open cover, so
`LineFrame.existsUnique_descend` from [TwistedStabilizer](TwistedStabilizer.md)
glues the images uniquely. `glue` proves injectivity and multiplicativity
by testing on the same sieve. For surjectivity it applies the inverse
local equivalences to the restrictions of a given point. Applying the
forward equivalence on each refinement verifies compatibility of these
preimages, so they glue to a section of $J_D$.

`glue_natural` compares the two restrictions after one more framed base
change. Converting back to characters gives the chart `descend`.
Evaluating the gluing identity at the identity map of a framed test gives
`descend_spec`, hence the formula `IsLineTwist` in every line frame.

## Change of lift and uniqueness

`move_restrict` uses naturality of the group action. In a line frame,
`untwist_move` uses `W.twistedAction_chart` to commute translation with
untwisting. For $q=(w,\theta)$ the lift is acted on by $w^{-1}$ in the
original outer frame, and the outer frame changes by right multiplication
by $\theta$. The local formula therefore reduces the deck identity to
`H.RespectsDeck` with the same character change $(w\,a(\theta))\chi$.

Units are points of the multiplicative group, so `unit_ext` checks equality
of units on framed tests. This proves the deck identity globally. The same
argument applied to each character of each section shows that the local
formula alone determines the chart uniquely.
