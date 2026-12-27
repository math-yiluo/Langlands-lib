# Central projection with stable test representatives

Arthur, *A stable trace formula II. Global descent formulas*, p. 15 and
pp. 23–24, uses the stable restriction of the smaller residual in the
proper sum. The restriction is the one in *A stable trace formula I.
General expansions*, §7, (7.3)–(7.5). A change of ambient group by a
central extension can affect the exceptional case in this argument.
For instance the principal auxiliary group for the extension can have
trivial central datum before projection. That torus cannot contain a
positive-dimensional extension kernel.

`PeriodTransfers.ExceptionalCuts` is an additional local interpolation
hypothesis motivated by the stable test support used on p. 26 of II.
It concerns only the paired test spaces. For each pair on the exceptional
quasi-split group, prescribe finitely many extended rows per part on
each side, with the sets of parts locally finite on bounded supports.
Require another pair in the projection relation, agreeing with the
original evaluations on the prescribed stable rows and vanishing on
the prescribed nonstable rows. This holds pointwise in the central
variable on the first side. The two prescriptions can involve different
central data. Existence of such simultaneous interpolation is left open.

`residualRows` uses local finiteness from coefficient induction and
the finite support of individual coordinate vectors. `lower_cut` expands
the residual at a replacement test and compares it termwise with the
stable sum on the original test. A nonzero evaluation on an admissible
test forces admissibility of the row, so extension by zero causes no
additional term.

`representatives` uses the original auxiliary tests in strictly smaller
derived dimension, where the p. 15 hypothesis gives support. In the
exceptional case it applies interpolation to the two residual supports.
`proper_of_cuts` then proves the projection formula for the proper sum
by induction on the derived dimension with quasi-split groups first.
It applies (2.5) and the recursive proper formula to the replacement
pair. Subtraction gives the residual integral, hence the required stable
integral for the original transfers. The final finite weighted sum uses
the original matching tests and the bijection of representatives.
This reasoning requires no comparison theorem for the exceptional group.
