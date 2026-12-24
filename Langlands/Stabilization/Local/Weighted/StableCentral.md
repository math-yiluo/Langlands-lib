# Stable central expansions on a semisimple fibre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.6, pp. 405–406, tests the stable expansion of II.3.7, pp. 289–292,
on functions with zero stable orbital integrals. `StableDevelopment` groups
the terms of this expansion for one distribution and one system $B$.

## Source and central parameters

`StableClassParameter.atClass` is the filter on regular points induced by
neighborhoods of a parameter value $c$. `inputs` is `Expansions.stableFibre`
for this filter and the stable rows on the Levi. `Developments` asks for the
data only on nonzero elements of this space lying in `stableSourceOver` for
the semisimple fibre of $c$. The latter condition specifies geometric support
on actual points. Passing from that condition to the filter condition uses
clopen localization.

`StableCentralChart` has a homomorphism from a split torus into twist-fixed
central points and compatible measures for each translation. It specifies
nonzero wall characters and a nonnegative radius tending to zero, bounded
near one by a multiple of the coordinate radius. Near one off the walls the
translated semisimple set must be an ambient-equisingular stable class. The
distribution is translated by the transpose of `invariantMap`.

## Levels of the expansion

* The constant term is the unshifted stable weighted integral.
* For the ambient Levi, `row` is an `Expansions.StableRow` of positive
  relative rank with a positive common denominator. Its `sigma` is the
  recursive coefficient of II.3.5, p. 285. The test functional on the
  induction quotient must pair every representative with the actual constant
  term `L.constant laws` of the test. `top` sums the resulting evaluations
  on the ambient classes. `Lifts` requires the coefficient for each class
  to be in the image of `stableCoefficient`, as in III.7.6(i).
* `StableMiddle` represents an intermediate contribution with its induced
  coefficient already valued in stable geometric distributions. The Levi
  must be strictly larger than the starting Levi, and its stable inputs must
  be selected by the induction predicate and have the same ambient stable
  rows. The indexing set is finite and may contain several contributions at
  a Levi. `StabilityAssertion` requires II.1.10 on the selected inputs.

For each test the translated integral is equivalent, with power saving on
admissible domains, to a representative whose germ near one modulo Haar-null
sets is the sum of these terms. The coefficients, chart, and their attachment
to this expansion are supplied together. No relation between the list of
walls and the row's roots is needed beyond the given estimates and genericity.

`ConstantStable` asks that the Levi constant term preserve the stable kernel.
`RegularStability` is the measured stability condition on the intersection of
the stable dual with `regularGeom`. `Equisingular` specifies the expansion on
stable rows used to extend that condition by II.2.10, p. 273.
