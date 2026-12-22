# The adelic discrete trace at fixed radius

Arthur, *A stable trace formula I*, §3, pp. 39–40, (3.5)–(3.6), evaluates
an adelic test at fixed radius and central character. In §7, p. 101,
(7.11), this distribution supplies the ordinary side of the inductive
definition. The passage from finite sets of places to adelic tests also
occurs in *A stable trace formula III*, §9, pp. 131–132.

`AdelicDiscrete.Tests D` is the finite direct sum of the ranges of central
projection from norm-one tests for the components of the global K-group.
`extend` uses the outside units of `DiscreteSystem.Level`. For real
\(t\) (intended to be nonnegative) and projected tuple \(g\), `value` is
\[
  \sum_i I_{t,\mathrm{disc}}^{G_i}(g_i).
\]
Each term uses `DiscreteComponent.projected` on `sectionMap`, the same
linear section as `CentralDatum.Level.lift`. This keeps the component Haar
measures and the probability measures on the principal central quotients
of `discreteAt`. Both `value` and `character` therefore reduce by definition
to their level versions on every unit extension. `project_sectionMap`
checks that the lift has the prescribed central projection.

`eventually_range` applies `eventually_discreteLevel` to the tuple of
these lifts. For two tuples take the intersection of the two eventual
conditions. At the same set of places the two refinements have the same
outside levels and torus subgroups, so `Refines.enlarge` transports one
level presentation to the other without changing the adelic tuple.

Given `Level.Estimated` for all tests at all refinements of a fixed
level, `distribution` makes `value` a linear form. The proof checks
addition at a common level and scalar multiplication at a single level,
using `discreteAtLinear`. By `eq_iff` these level values determine the
form uniquely. Applying `discreteAt_expansion_all` at a level representing
\(g\) gives `expansion`, the sum of `aDisc` times `character` over the full
unitary fibre with its central character. The estimates remain explicit
hypotheses. No stability or identity with an endoscopic sum is asserted.
