# Taylor coefficients on the space of holomorphic functions

`analyticTaylor` associates a convergent power series to a function analytic at
a point, using coordinates translated to that point. Evaluation recovers the
function near the point. Uniqueness of convergent power series from their
evaluations makes this construction invariant under equality of germs.

`coeff_analyticTaylor` expresses a coefficient through evaluations of the
iterated derivative on tuples of coordinate vectors. The iterated derivative
sums the multilinear expansion over permutations of its arguments. Each
permutation preserves the exponent of the tuple and reindexes the sum for the
coefficient. Dividing by the number of permutations gives the coefficient.

In the compact-open topology on holomorphic functions, continuity of the
iterated derivative follows from Cauchy's estimate. Evaluation on each
coordinate tuple and summation then give `continuous_holomorphicTaylorCoeff`.
This supplies the coefficient continuity used in the proof of closedness of
relations among coherent sections. [Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
