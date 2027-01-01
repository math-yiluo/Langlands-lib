# Compact lifting and bounded orbital classes

Let $A$ be local matching data over a characteristic-zero nonarchimedean
local field. Write $R(S)$ for `A.N.normRegion S`, the rational target
points related to a point of the rational source set $S$. Write $B(x)$
for `A.activeLocus x`, the projected norms of regular source points with
nonzero evaluation on the source orbital class $x$. Both sets are stable
under geometric conjugacy among rational target points.

## Compact lifting

`compact_lifting` proves that any compact subset of the matched locus is
contained in the interior of $R(S)$ for some compact regular source set
$S$. At a matched point choose an auxiliary lift and a regular source
match. The transfer of measures gives an open partial homeomorphism of
neutral centralizer point groups near the identity. On the target side
choose a compact identity neighborhood in the range where all translates
of the base point remain matched. Invert the partial homeomorphism and
translate the original source match. This continuous image is compact,
and `NormLift.translate` relates the translated points. Strong regularity
on the target then implies regularity on the source.

The resulting norm region covers the projection of nearby points in the
auxiliary centralizer slice by `RegularSlice.project_mem`. The slice
neighborhood theorem, geometric invariance and openness of projection
give a neighborhood in the full base group. A finite subcover and the
union of the corresponding compact source sets suffice for the original
compact target set. This constructs sets of representatives without
choosing a continuous global section.

## The criterion

`boundedClasses_iff` gives the equivalence

$$
x\in A.\mathrm{boundedClasses}
\quad\Longleftrightarrow\quad
\overline{B(x)}\subseteq A.N.\mathrm{strongLocus}.
$$

The forward implication is `closure_active_of_bounded`. For the reverse,
strong points in the closure of the matched locus remain matched. Fix a
test representing $x$. By `active_pair`, each active point is related to
a regular source point where the test is nonzero. Indeed, if the test
vanished on the whole rational orbit of a contributing source point, its
weighted orbital integrand would be zero. Conjugation preserves the norm
relation. By `boundedNorm` applied to the compact support, the active
points have representatives in a compact target set $K$ up to geometric
conjugacy. Apply compact lifting to $K\cap\overline{B(x)}$ and use
geometric invariance of the resulting norm region to recover every active
point. This is the bound required for every active row.

`A.activeBoundary x` is the set of points of $\overline{B(x)}$ outside
the strong locus. By the criterion, it is empty exactly for bounded
classes. It equals the intersection of $\overline{B(x)}$ with the
frontier of the matched locus. Indeed, a strong limit of matched points
is matched and hence interior, and every matched point is strong.
In particular the active boundary is closed.

`closure_active_pair` retains a point of the nonzero set even in the
limit, with the pair now in the closure of the regular matching relation.
Local constancy makes the nonzero set compact. If its product with the
limiting target singleton missed the closed relation, the tube lemma
would separate an entire target neighborhood from activity. Hence
each point of the active boundary is the second coordinate of a singular
pair over a nonzero value of the test. Thus `bounded_of_vanish` applies whenever the test vanishes on the first
coordinates of `A.singularPairs`. This is a sufficient condition on a
representative. The equivalence above concerns its orbital class.

These support results are derived for the transfer equations of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i), pp. 95–96. No variation of transfer factors is required here.
