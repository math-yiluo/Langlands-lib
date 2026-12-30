# Geometric character heights on a tame chart

For a chart $C$ realizing a transport, `OriginMove.tame_val` constructs the
additive function on geometric characters given by valuation at a geometric
point fixed by the subgroup fixing the tame field. Its values are rational
with denominator prime to the residue characteristic.

First `eval_chart` identifies the value of a geometric character on a chart
torus point with evaluation of its restriction to the split maximal torus.
The conjugating element cancels in the character. This also computes the
valuation on a `PowerShift` in `val_power`.

For a Galois element $\sigma$ fixing the tame field, a tame operator realized
by $\sigma$ is also realized by the identity. Its weight action is therefore
idempotent by `WeightImage.weight_mul`, hence trivial. The torus clause of
`Chart.Realizes` now says that evaluation on torus points transforms by
$\sigma$ on the values. By the Galois formula for `rationalCharacterEval`
this means the inversely transported character agrees with the given
character on the torus. `Chart.character_ext` detects equality from these
values and `OriginMove.torus_injective` detects equality on the group.

Consequently every geometric character value at the given point is fixed
by the subgroup, so belongs to the tame field by infinite Galois theory.
`PositionDescent.val_tame` gives the rational numbers and the denominator
condition. The valuation of a product and injectivity of the embedding into
the extended reals give additivity.
