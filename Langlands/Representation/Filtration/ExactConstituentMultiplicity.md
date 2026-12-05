# Constituent multiplicities under an exact functor

For an actual finite-length smooth representation, `factorMap` has
nonnegative coefficients. The coefficient of an irreducible is positive
exactly when that irreducible is a subquotient. These facts follow from
the irreducible Grothendieck basis and the subquotient characterization of
positive composition multiplicity.

`sum_factorMap_coefficient_le_exactImage` expands a source class in that
basis and applies `FiniteLengthGrothendieckGroup.map` for a functor
preserving finite length and short exact sequences of finite-length objects.
After evaluation at a target irreducible \(D\), this gives a sum of products
of two nonnegative coefficients. Each source class whose image contains
\(D\) as a subquotient has a target coefficient of at least one. Summing
the source coefficients over any finite set of such classes bounds the
coefficient of \(D\) from below.
