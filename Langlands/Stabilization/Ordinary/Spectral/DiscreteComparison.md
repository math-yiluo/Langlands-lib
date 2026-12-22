# Finite-place tests for the discrete comparisons

Arthur, *A stable trace formula III*, §9, p. 129, sums (9.1) and (9.2)
over infinitesimal characters of a fixed imaginary norm. The two expressions
that result are the difference of the endoscopic and ordinary discrete traces
and, for a quasisplit group, the quasisplit subtraction on unstable tests.
`Diagram.differenceAt` and `Diagram.stableAt` restrict the recursive expressions
of `DiscreteInduction` to the projected tests of a discrete level. The ordinary
term is `discreteAt`, as in *A stable trace formula I*, §3, (3.6).

`stableAt_eq` expands the recursion of I, §7, (7.11). `differenceAt_quasi`
uses the same recursion to cancel the difference on every quasisplit test.
In particular this cancellation is independent of whether the quasisplit
subtraction is stable.

`lowerNull_iff` applies `Restrictions.kernel_le_iff` to each proper datum.
Vanishing on the span defining the transfer quotient amounts to vanishing
on each target tensor whose selected orbital rows vanish. `lowerNull_iff_discrete`
rewrites this as equality of the ordinary and proper terms on the restricted
tensor, at the radius translated by the parameter of that link. These tests
refer to the rows of the given transfer and do not identify their kernel with
any other geometric definition of instability.

`endoscopic_eq_iff` uses `AdelicDiscrete.eq_iff` to reduce equality of adelic
forms to vanishing of the difference on refinements of the base level.
`endoscopic_eq_iff_above` allows any additional fixed finite set of places.
Indeed every projected tuple occurs on a refinement at every sufficiently
large set of places by `AdelicDiscrete.eventually_range`. Finally,
`weighted_iff_levels` uses uniqueness of the sum in `endoscopic_hasSum` to
replace the endoscopic expression by the sum over all elliptic classes with
weights `Setting.iota`, assuming elliptic relevance of the quasisplit principal
class and its unit weight.

These equivalences use the data and hypotheses of `Diagram`, including
cofinal estimates, transfer realization, support and dimension bounds. They
neither identify the shift nor establish stability, the non-quasisplit
comparison or the individual infinitesimal-character identities.
