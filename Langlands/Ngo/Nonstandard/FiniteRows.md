# Finiteness of total stalks and support rows

For the use of exterior modules in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.6–7.7, the sum over cohomological degrees has to be
finite dimensional. These lemmas derive this condition for the total
stalk and the ordinary rows of the support summands.

`intervalInclusion` includes a direct sum over a closed integer interval
in the direct sum over all integers. `finite_sum_of_interval` assumes
each summand finite dimensional and each summand outside the interval
zero. Direct sum induction proves that the inclusion is surjective. Its
source is a finite direct sum, so its target is finite dimensional too.

* `finite_stalkTotal` uses the ordinary lower and upper bounds in the
  definition of a bounded constructible complex. The geometric fibre
  functor takes the vanishing cohomology objects outside those bounds
  to zero.
* `finite_supportRow` uses the bounded projections of a
  [perverse splitting](../Support/StalkRows.md). Outside the interval,
  the identity of each shifted perverse summand factors through a zero
  projection. Faithfulness of the shift reflects this vanishing. The
  same holds for every chosen retract and hence for each of its stalks.

In both cases `finiteDimensional_stalk` supplies the finiteness of the
individual ordinary stalk spaces. Neither result requires a cap action.
