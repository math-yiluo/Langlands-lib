# Regular restriction of scalars has full measure

Let $E/F$ be a finite extension of a nonarchimedean local field, with
its module topology. Fix an $F$-basis $a$ of $E$. Suppose there is a
matrix in $\mathrm{GL}_n(E)$ whose restriction of scalars in this basis
is regular semisimple. Then the set of matrices whose restrictions are
not regular semisimple is null for every Haar measure on $\mathrm{GL}_n(E)$.
This is the full-measure condition for cutting off tests on the inducing
group by the regular locus in the ambient group.

`cyclicInductionRestrictionConull` adapts the coordinate argument of
`sigmaRegularOpenConull` in `RegularSetOpenConull`. Use a basis of the
matrix space over $F$ and apply `restrictionMatrixAlgHom` to its basis
vectors. Their linear combination with indeterminate coefficients gives
a matrix over a polynomial ring. The resultant of its characteristic
polynomial and the derivative specializes to the regularity test of
`RegularLocusPolynomial` because restriction of scalars is linear over
$F$. Evaluation at the given regular restriction shows this polynomial
is nonzero. In coordinates its zero set has additive Haar measure zero
by `ae_eval_ne_zero`. Pulling back through the open embedding of the
units preserves nullity by `measure_preimage_unitsVal_eq_zero`.
