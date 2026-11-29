# The chart-section sheaf on the original-chart domain site of a fixed atlas

Fix an indexed affinoid atlas `a` over a complete ultrametric
normed field `K`. The objects of the site are those of
`OriginalChartDomain a`: the subsets whose contained original
charts of `a` form a quasinet in their relative topology. The
topology is `quasinetTopology a`. On each such domain `D`, the
section algebra `Sections D` consists of the tuples of elements
of the full affinoid algebras of the original charts contained
in `D` that satisfy every nested-chart bounded restriction
equation. These are the chart sections of the subspace atlas
`domainAtlas D`, which the quasinet hypothesis constructs. For
a subset outside this class, the contained charts need not
cover it, and no section algebra is defined here.

Restriction to a smaller domain, `sectionRestriction`, retains
the corresponding chart elements, and `sectionPresheaf` is the
resulting presheaf of commutative `K`-algebras. On an original
chart, `sectionsChartEquiv` is evaluation on its greatest
contained chart, the chart itself. It identifies the section
algebra with the entire original affinoid algebra.

A covering sieve selects a locally refining subatlas of its
target domain. Pull the covering sieve back to each chart and
refine its covering domains by their contained original charts.
The matching sections on the selected charts are compatible.
The chart section refinement equivalence then produces a unique
section on the target. Its restrictions to every domain in the
sieve agree with the matching sections, as can be checked on
each of that domain's original charts. This proves
`sectionUnderlying_isSheaf` for the underlying sets. For
`sectionPresheaf_isSheaf`, a matching family of algebra maps
from a commutative `K`-algebra is glued elementwise, and
separation shows that the glued map preserves the algebra
operations. `sectionSheaf` bundles the result.

The source is V. G. Berkovich, *Étale cohomology for
non-Archimedean analytic spaces* (1993): Definition 1.2.3,
printed p. 16 (PDF p. 13), for the chart algebras and bounded
restrictions, and §1.3, Definition 1.3.1, Proposition 1.3.2 and
the structural sheaf construction, printed pp. 23–25
(PDF pp. 20–22). Berkovich's analytic domains and structural
sheaf use all affinoid domains of the analytic space. The
construction here is derived: it applies his quasinet covering
and gluing rule on the domain category of the fixed atlas `a`,
with only the charts of `a`, and recovers the affinoid algebra
on each original chart. A nonempty affinoid domain that
contains no chart of `a`, such as one component of the two-point
space `M(K × K)` with the atlas consisting of the whole space
alone, is not an object of this site. The empty subset is an
object for every atlas, because its quasinet condition is
vacuous. The module does not compare
these sections with the structural sheaf on all analytic
domains.
