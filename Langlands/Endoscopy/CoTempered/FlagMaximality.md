# Inclusion and maximality of standard flag stabilizers

Let $B$ be a `StandardFlags` family for a rational chart. A set $s$ of
indices imposes all corresponding maximal conditions, with stabilizer
$P_s$. The empty set gives the entire group and union gives intersection.
`stabilizerOrderEmbedding` expresses the equivalence
$$P_s\subseteq P_t\quad\Longleftrightarrow\quad t\subseteq s.$$
For the forward direction, an index in $t$ missing from $s$ would give
a separating point in $P_s$ outside $P_t$. The converse follows from the
definition of the intersection. Conjugating both subgroups by the same
element preserves the criterion.

`conjugate_stabilizer_maximal_iff` and `stabilizer_maximal_iff` test a
given flag for maximality among proper rational parabolic point images.
The test is that its set of distinct maximal conditions is a singleton.
Indeed, a proper stabilizer must impose some condition. Its containment
in that one maximal parabolic must be equality if it is maximal, so the
inclusion criterion rules out a second index. The converse uses the
single-index classification in `FlagParabolicClassification`. If the
index type is empty, that classification of all parabolics by conjugated
intersections also gives `parabolic_eq_top_of_isEmpty`.
