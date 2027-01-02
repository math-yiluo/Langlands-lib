# The cost step from selected auxiliary occurrences

`DescentCostStatement` gives a sufficient condition for the nonstandard step
in the simultaneous induction of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.5.8, pp. 703–704. The nonstandard
integer is `inductionBound`. For products it is the maximum of the integers
of the factors (vol. 1, III.6.1, p. 376). The auxiliary calculation uses the
particular triplet of III.6.2 and the argument of vol. 2, VII.9.6–7,
pp. 929–932.

Fix families `H` of hosts and `M` of presentations over all number fields.
At a presentation $R$ the predicate `Selected` asks for a calculation and a
diagram of its remainder. They carry the hypotheses `DescentSelected.Children`
and `DescentSelected.Data`, and the precise occurrence in this calculation
must be realized in `H`. In particular the comparison for the good child
fibres uses the reciprocal component factor of VII.5.8, pp. 828–830. The
positive power printed in VII.3.2, p. 789, defines a separate distribution.
The two totals and the exceptional comparison at the parent are derived
when converting the reduction to a decomposition.

A `Reduction H M n` is built by the following rules.

* Use a chosen presentation at cost strictly below $n$, or a diagonal
  presentation with the common chart, measures, identity Lie maps and finite
  slices of `Presentation.Decomposition.diagonal`.
* Give `Selected` at the presentation itself, or give it at a presentation
  of the same triple at enlarged places with `ExpansionTo` back to $R$.
* Under the regular dimension and geometric assumptions for rescaling,
  give a reduction for each rebuilt normalized presentation at the same
  cost with good places, rows and local conditions.
* Give reductions for both factors of a regular measured product whose
  two diagram maps cover the vertices. Both factors may have cost $n$.

Assume the rank, bound, strictness, restriction, coverage, selected
calculation, occurrence and diagram results in `DescentCost.Inputs`.
When `H.Ready n` holds, every such reduction of a presentation of cost at
most $n$ gives a `Presentation.Decomposition M n`. In particular `AtCost`,
which asks for reductions of the chosen presentations of cost exactly $n$,
implies `M.Factored n`.

Finally assume the simultaneous, residual, spectral and factorization
statements, the host premises under the earlier host and cost hypotheses,
and `AtCost H M n` whenever `M.Below n` and `H.Ready n` hold. Then every
host in `H` is solved and `M.Below n` holds for every $n$. The construction
of the reductions and the host premises remains an assumption.
