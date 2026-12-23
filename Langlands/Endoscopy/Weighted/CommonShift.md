# Recovering the shift at the common representative

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, uses the same smaller Levi and central translation in the
class comparison (3)–(4) and the passage from (5) to (6).
`CommonTwists.Shift` records coordinates for this comparison at the
specific vector `x` chosen in `CommonTwists`. Its ordinary Lie point is
`x` itself, so its rational orbit indices can be used for the common
family.

`exists_shift` assumes the auxiliary pinned group `b₀` is quasi-split.
`diagramLieParameter` gives a central lift and a section. Specializing
the parameter's descent to those choices gives a regular toral triple,
the description of the barred class and the prescribed central
coordinate. The common representative map projects `x` to the inner
class of the smaller covering Levi. `diagramInnerClass` identifies this
class with the stable toral class at the recovered parameters. The
right inverse property at `x` supplies the base point equality.

`Shift.shifted` packages these data as a `ShiftedClass`. `stable_eq`
identifies the inner class with the rational part of the geometric orbit
of the projected vector. `shifted_mem` transports membership in the
shifted class along `base_eq`. These results use the common family as
input and do not assume a choice of orbit transporters in the ambient
group.
