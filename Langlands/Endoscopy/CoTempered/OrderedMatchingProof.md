# Proof of matching from the product quotient charts

`orderedMatching` proves `OrderedMatchingStatement` of the module
`Langlands.Endoscopy.CoTempered.OrderedMatching`. The passage from
cycle and residual equalities to the matching hypothesis of the twisted
Levi normalization uses the following integration argument. The private
function `value` is the integral of the integrand of a `Form` against its
measure.

For a single class, pull the full integrand back by the measurable
equivalence in `Splits`. The source integrand is integrable on the full
stabilizer quotient by `Transfer.OrbitalStatement` and multiplication by
the constant raw factor. On the target, integrability is part of the
stable space data. Measure preservation therefore gives integrability on
the product. Fubini computes the integral by first integrating over the
residual quotient. The pointwise equation in the chart takes the common
scalar and the cycle weights outside this inner integral.

The lemma `change_variables` also gives integrability of the resulting
function of the cycle quotient. This permits `sum_split` to reindex by
the representative bijection and bring the finite sum over residual
classes inside the cycle integral. There is no regularity assumption on
the choice of slices as a family. The sum at a cycle orbit point equals
the given Schwartz–Bruhat function there by the slice equations. Summing
over the cycle representatives leaves the cycle product sum times the
row scalar.

In `source_sum` and `target_sum`, summing the values of the individual
forms over the subtypes of representatives gives the raw transfer sum and the stable
orbital integral. For the chosen full row the resulting values are
$ca\,O.\mathrm{productSum}(\gamma,p)$ and
$c\,E.\mathrm{productSum}(\gamma,q)$. They agree by the cycle equality.
The conversion formulas of `Transfer.MatchingStatement` multiply both
sides by the same discriminant factor. Its equivalence with normalized
matching now yields `Transfer.Matches` on the full datum.
