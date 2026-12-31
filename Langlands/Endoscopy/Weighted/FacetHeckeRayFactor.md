# The grade kernel and a ray fixer

`Chart.factor_grade_ray` is the geometric factorization used for both the
lower and parabolic comparisons. Let a cocharacter point `x` lift translation
by the rational displacement `l` of its integral pairing. Let `v` be incident
to the alcove of `p`, and let `I` be its pointwise fixer. Suppose the negative
roots of `l` occurring in depth zero at `v` are negative on `p - v`. Given
the base index formula and existence of lifts, each element of `I` is a
product `k y` with `k` acting trivially on all grades at `v` and `y` in
`x^m I x^(-m)` for all nonnegative `m`.

`factor_translation_at` gives the opposite-ray decomposition. The criterion
`HeckeRays.move_to_ray` reduces the conclusion to comparing three successive
forward conjugates in `I`. Each fixes `v` and a point `v + ε l` in the same
closure by `ray_inClosure`. Each of the first two also fixes `v - l` since
its next conjugate fixes `v`. Thus `InApartment.conjugate_mem_gradeKernel`
applies. The alcove fixer is compact open and the grade kernel is open,
hence closed, as required by the compactness argument.
