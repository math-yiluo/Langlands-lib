# Specializing the refined diagram on a marked occurrence

`StarRefinedStatement` is a reduction for the diagram of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§§6.4–6.5. It concerns a `StarMarked` occurrence, its actual standard module
and the paired operator in the binary realization of the one-block induction.
The packet hypotheses here are normalization and multiplicativity of the
operators and multiplicity freedom of the residual packet.

`StarRefinedAt` requires second countability and a `RefinedCompact` model
based on the middle summand of that standard module. Its two predicates
refer to **one** such model.

* `RefinedSelection` specifies the action on the sorted factors, the Jacquet
  test, the nonzero multiple of the convergent reordering integral with its
  parabolic flags, and the comparison of composition factors.
* `RefinedAnalytic` specifies the GL block, the reflection identity, the
  tensor slices, admissibility, regularity of the intermediate arrows, the
  upper line, the reordering comparison and the integral realization of the
  normalized lower line.

Assuming the one-block, residual duality and diagram regularity statements,
the conclusion gives a column for this standard module and `StarPathsAt`
for its maps. In particular the weight at the inducing class is nonzero,
the maximal normalized operator is injective and the two residual parameters
have the required dualities. The two predicates above leave the geometric
and analytic realizations as explicit inputs.
