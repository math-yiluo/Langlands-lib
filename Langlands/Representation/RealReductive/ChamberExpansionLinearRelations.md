# Linear relations between shifted chamber expansions

`polynomial_eq_of_shifted_sum` transfers a finite linear relation between
sums of expansions to the polynomial at each exponent. Multiplication by
$e^{-\gamma(H)}$ for a sum $\gamma$ of positive roots makes the polynomial
at $\nu$ come from the original exponent $\nu+\gamma$. The statement
allows arbitrary fixed arguments, and requires convergence on the open
minimal chamber of an inner-type group.

The proof uses the `combination` construction of `HilbertNilradicalVanishing`.
The union of the leading sets is finite and dominates the support of the
difference because each shift is in the positive root monoid. Reindexing
by translation and taking the linear combination gives a sum of zero.
Summability of a complex family implies summability of its norms, so
`chamberExpansionVanishing` applies. `polynomial_eq_of_same_sum` freezes
the second argument and takes a single shift of zero.

The differentiated expansion also has finite leading exponents. A vanishing
polynomial still vanishes after applying the differential operator, so
`hasFiniteLeadingExponents_of_rootShifts` applies with the original leading
set. These facts implement uniqueness in the comparison of coefficient
exponents with ordinary split characters in Borel–Wallach (2000), IV.2.5,
pp. 79–80.
