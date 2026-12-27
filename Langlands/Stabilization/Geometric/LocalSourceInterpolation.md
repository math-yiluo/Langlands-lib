# Gluing the ordinary and principal stable germs

This module implements the interpolation step of Arthur, *A stable
trace formula III*, §3, pp. 31–39, in the source orbital chart. It
uses the expansions that give (3.3)–(3.4) and the principal case of
(3.5). The rows are ordinary evaluations or stable regular sums.

`Separates` means that zero evaluations on the common regular locus
of the Levi and ambient group imply zero evaluations on the whole
regular locus of the Levi. The two cases follow from `leviSeparation`
and `Equisingular.stable_detect`. In `fibre_ext` a clopen cutoff
localizes the difference of two compact classes to a neighbourhood
where their common regular values agree. Separation kills this
cutoff against every distribution in the dual of the row quotient.
A distribution on the fibre is unchanged by the cutoff. Thus the two
classes have the same singular evaluations there.

For \(I\) linear in the distribution and the test, `Germs` requires a
compact class at every inhabited parameter and test. It represents
\(I\) on the singular fibre and on sufficiently close common regular
rows. The two applications use a test class map \(q\).

* `ordinary_germs` obtains this property for the endoscopic minus
  invariant integral evaluated at \(qf\). It uses paired weighted
  expansions, the alternatives for the ambient term and the
  convergence of regular rows in the equisingular domain. The lower
  germ comparison follows from the earlier integral comparisons and
  developments by `prior_germs_of_comparison`.
* `stable_germs` obtains it for the principal stable weighted integral.
  Here \(qf\) lies in the stable kernel of the ambient group. The
  proof applies `PrincipalExpansion.exists_local_epsilon` with the
  stability induction hypotheses, prior stable developments, the
  equisingular convergence and the stable ambient alternatives. The
  representative of a compact stable class can be lifted arbitrarily
  through the stable kernel because the evaluations factor through
  that quotient.

## Compact correction and singular values

`glue` applies to any selected family of common regular rows. Suppose
the sum of the prescribed values and the evaluations of an almost
compact correction has support in a compact set of inhabited
parameters. At each parameter in that set, add the corresponding
height slice of the correction to a representative from `Germs`.
On the open complement use zero. `glueEvaluations` combines the
local representatives by clopen cuts into a single compact class
with the prescribed corrected values on the family.

`extend` applies to any almost compact class with the desired
uncorrected values on the full common regular locus. Its component
at a given height has the same regular germ at the corresponding
parameter as the local representative. `fibre_ext` and `value_eq`
give evaluation at every geometric distribution in the row dual,
with only finitely many height contributions. The support bound,
identification of the compact modification, and realization of
the central character condition are separate from these assertions.
