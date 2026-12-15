# Detecting an atom in the permutation orbit

`HasHeightReflection z` means that reflecting the tuple across the imaginary
axis, $z_i\mapsto-\overline{z_i}$, only permutes its entries.
`HasBoundedSquareEvaluation.heightShift_atom` concerns a finite measure on
complex tuples whose real parts are uniformly bounded almost everywhere and
which satisfy this reflection condition almost everywhere. If evaluation at
$s$ is bounded for the square integral of finite linear combinations of height
shift characters, some tuple in the permutation orbit of $s$ has positive mass.
The measure itself need not be invariant under permutations.

Write $H_y$ for `heightOrbitSum y`. On each reflected tuple, reindexing shows
$H_{-y}=\overline{H_y}$. The tests $H_y+H_{-y}$ and $i(H_y-H_{-y})$ are real
there and bounded for each fixed $y$ by the bound on real parts. Both belong
to `heightShiftAlgebra`. If all points of the target orbit had measure zero,
remove these finitely many points from the conull set where the assumptions
hold. `HasBoundedSquareEvaluation.exists_eq` then supplies a remaining point
where both tests have the same values as at $s$ for every $y$. Adding and
subtracting gives equality of the orbit sums. This contradicts
`exists_perm_of_heightOrbitSum_eq`.
