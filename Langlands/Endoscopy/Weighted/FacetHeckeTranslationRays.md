# Two rays of an alcove translation

This is an auxiliary deduction from the Iwahori index formula and the
existence of lifts. It applies to a translation in any direction.

The `m`th power translates positions by `m` times the displacement.
In each root coordinate the points obtained at times `-m`, `0`, `n`
are ordered, in one order or the other. Thus a wall cannot strictly
separate the middle point from both others. The disjointness criterion
for length gives length additivity. A lift preserves the wall parameters
by transporting the grade cuts. In using `wallParam_image`, minimal roots
are constant on positions since differences on roots agree with invariant
directions. This yields `param_translation_powers` by the product formula
for length-additive pairs.

`Chart.factor_translation` applies the index formula to the powers of a
lift, obtaining precisely the multiplicativity needed in
`HeckeRays.factor_conj`. The first factor stays in the fixer under forward
conjugation and the second under backward conjugation.
`Chart.factor_translation_at` carries this to any alcove obtained by a
lift. Conjugating the translation back to the base alcove gives another
translation by the linear-part formula on differences of positions.
