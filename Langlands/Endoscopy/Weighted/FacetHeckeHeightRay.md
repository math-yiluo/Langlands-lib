# Two applications of the ray factorization

These comparisons apply the grade-kernel factorization to the two different
directions used in the single-field formula.

## A parabolic direction

A point `y` of a compact subgroup that belongs to the parabolic leaves all
Iwasawa heights invariant under left multiplication. The subgroup has finite
index over its intersection with the open base compact, so a positive power
of `y` lies in the base compact. The height shift of this power vanishes,
and additivity on the left then forces the shift of `y` itself to vanish.

`Parabolic.heightVector_grade_move` uses the cocharacter of the parabolic
and its inverse uniformizer point from `exists_ray`. Its negative roots
are negative on the base chamber direction. Apply `factor_grade_ray` to
the inverse of the given alcove fixer element. The resulting ray factor
has all conjugates by nonnegative powers of the contracting point in the
compact alcove fixer. Thus it lies in the parabolic by the compactness
criterion for Laurent coordinates. Inverting the factorization puts its
inverse on the left, where it contributes zero height shift. This leaves
only the action of a grade kernel element.

## The lower direction

The displacement from the incident position `v` to the base position `v₀`
agrees on all roots with an invariant rational direction. Clearing its
denominators gives an apartment cocharacter with root values `M` times
those of `v₀ - v` for some positive integer `M`. Its negative roots at
`v` have the required signs by `LowerAlcove`. The ray factor in
`At.lower_factor` fixes `v` and its first translate. It therefore fixes
the point at fraction `1/M` of their segment, which agrees with `v₀` on
all roots. The split bounds at this point are exactly the base bounds.
The ray factor thus belongs to the base compact.
