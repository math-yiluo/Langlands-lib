# Motion at all pairs of positions

This module derives two tools for comparing normalizers from the position,
height and filtration equations. It uses the projections of
`FacetMotionDirections` throughout.

## Displacements and projections

`Transport.FixedDirection` means invariance of a rational form under each
automorphism of the character lattice in the transport. `SameEvaluations`
compares two forms on all roots and on every fixed character. For the
difference of two positions, the shifts in the position equations cancel.
Its average over the finite weight image therefore has the same evaluations.
Under the rank and good characteristic bounds the order of this image is
prime to the residue characteristic, so the average also preserves tameness
of a tame difference.

`MatchingDirections` requires a shared fixed image for every fixed direction,
with `MovesDirection` in the two charts. Suppose there are moves from $v$ to
$w$ and from $v_1$ to $w_1$ in the first chart. Average $v_1-v$ and let $y$ be
the image of this average. The translated source has the same root values
as $v_1$. By applying the inverse moves and `Chart.splitBound_eq_iff`, the
translated target $w+y$ has the same root values as $w_1$. The height
equations give equality on restrictions of rational characters as well.
The difference of $y$ and the average of $w_1-w$ is thus invariant and zero
on all roots and rational character restrictions. It vanishes by
`SubsystemMotion.eq_zero_of_invariant`.

`MovesDirection.congr` now replaces the averaged displacements by the actual
ones in both charts. It uses the fact that restricted rational characters
are fixed by the transport. `Coordinates.MatchesMotion.extend` applies the
translation results to get the second move in the other chart and equality
of leading terms there.

## Choosing tame endpoints

Assume the good characteristic and rank bounds. The average from
`SpecialTame.exists_average` is an unnormalized sum. Subtracting this sum
divided by the group order from a position gives tame values on all roots,
since the transport shifts have a common prime-to-characteristic denominator.
If a rational element has an action on fixed directions, translate the source
by this displacement and the target by its image. The new target has tame
root values too. Indeed, the inverse move takes each geometric root vector
to a vector fixed over the tame field. Its filtration threshold at the
source is the root value at the target. To apply
`PositionDescent.tame_of_fixed_bound` one first replaces the source by a
tame representative with the same root values.

`Carries.tame_representatives` additionally assumes
`FacetTameRepresentativeStatement`. The displacement between endpoints with
tame root values is tame on roots and takes integral values on restricted
rational characters by the height equation. The additional hypothesis gives
a tame representative of that displacement preserving both sets of values.
Choose a tame source with the original root values and average the new
displacement between positions. Adding the average to the source gives a
tame target and a fixed displacement. Both the height and filtration
conditions survive these replacements.
