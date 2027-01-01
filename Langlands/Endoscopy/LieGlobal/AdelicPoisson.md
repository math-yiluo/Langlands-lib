# Regrouping Lie Poisson sums by adelic conjugacy

`AdelicPoissonStatement` concerns a connected reductive group over a number
field, with finite Lie coordinates, an invariant rational Gram matrix and a
standard additive character. The Schwartz–Bruhat test and its Lie Fourier
transform each have an elliptic projection. Use any set of regular vectors
with torus centralizer containing all rational vectors contributing to either
test, and take one base per stable class meeting this set. Choose compatible
orbital measures at each base and at every rational class in its stable orbit,
with equal rational stabilizer covolumes within each stable orbit.
`FactoredPoissonStatement` includes existence assertions for these choices.

For a base $X$, `AdelicClasses X` identifies rational classes in its stable
orbit when their chosen rational representatives are conjugate by the full
adelic group. `adelicClass` is the quotient map. This indexes precisely the
adelic orbits represented among those rational classes. The rational fibre
above $a$ is the inverse image of $a$ under this map.

`HasAdelicSum` asserts convergence of the orbital integrals and constancy of
the unweighted integral $J$ on each fibre. Every fibre on which $J$ is nonzero
is finite. With $d_a$ the representative chosen by `Quotient.out`, the series

$$
\sum_a \#\operatorname{rationalFibre}(X,a)\,J(d_a)
$$

sums to the sum of unweighted integrals over rational classes at $X$. The
cardinality uses `Nat.card`, whose value on an infinite fibre is zero. The
integral then vanishes on the entire fibre. After multiplying each inner sum
by its base covolume, the series over stable classes sums to the integrated
theta function of the original test, for both tests with the same measures.

This is the regrouping step in the direction of Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.9, p. 224. It retains the
actual fibre sizes and includes only adelic orbits meeting the rational
locus. The character expansion of these multiplicities and the comparison
of global volumes are separate questions.
