# Comparing ordered twists on generating tests

This internal criterion supplies the stable classes in
[LocalAubertTwistImage](LocalAubertTwistImage.md). It concerns the ordered
choices of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
§1.6 and Remark 1.6.1 (pp. 21–22), in the co-tempered argument of
Theorem 5.4.1 (pp. 102–103).

For each changed side separately, `StableValues.Generators` fixes a spanning
set of Schwartz–Bruhat tests on the connected group and a distribution for
each ordered row. A generator must have a stable class satisfying the local
projection conditions for the original side. The same class must reproduce
both the principal stable sums with their row ratios and the ordered
distributions on that generator.

`Generators.realize` extends this to all connected tests by induction on the
linear span. The local projection equivalence puts each class in the projected
submodule, where zero, addition and scalar multiplication preserve membership.
The principal and ordered equations extend by linearity. No independent choice
of a class for each row is made. `Generators.factor` first transports a side
test to its packet key and restricts it to the connected subgroup.

`Atlas.TwistProjection` compares the changed chart's normalized row vectors
with the original reference rows by a linear functional for each regular
parameter. On the source vector it gives the original full orbital integral
on supported tests. On the stable tensor vector it gives the product of the
two ordered distributions. The two identities are required independently
of matching.

For a normalized match, `Datum.equations_iff` gives equality of the two
vectors. Applying the functional to the equality and using the two factors
from `Generators.factor` proves the product equation for the stable classes.
`TwistProjection.image` therefore supplies `TwistImage`, and `linked` obtains
the principal links for both sides. Generating samples, the two identities
for the functional, and the underlying chart and transport comparisons
remain inputs. The functional need not have finite support.
