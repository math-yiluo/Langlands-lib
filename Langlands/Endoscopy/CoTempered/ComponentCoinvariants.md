# The Jacquet module of a concrete support grade

This internal comparison for the support calculation in the setting of
AGIKMS, Appendix B, keeps the full parabolic action. Write $P=P_s$ and
$U=U_s$. Let $L\subseteq S$ be consecutive steps in a $P$-invariant
filtration of the restriction of a smooth representation $A$. Suppose
$p:S\to Y$ is a surjective intertwining map with kernel $L$. For instance,
`ComponentOrbit` gives such a map by restriction to a fixed orbit.

Let $q:A\to A_U$ be the projection to the inducing coefficient of the
Aubert term. `gradeClass` is the surjection from $S$ onto $q(S)/q(L)$.
When compact subsets of $U$ lie in compact subgroups, `compareGrade` gives
a $P$-equivariant isomorphism
$$
 q(S)/q(L)\longrightarrow Y_U,\qquad [q(f)]\longmapsto [p(f)].
$$
Here `coinvariants` uses the actual subgroup copy of $U$ inside $P$ with
trivial character and the unnormalized action of $P$ on the quotient.

The proof compares the two kernels in $S$. The class of $q(f)$ vanishes
if and only if $q(f)$ equals $q(b)$ for some $b\in L$. By injectivity of
the map from $S_U$ to the ambient coinvariants, this says $f-b$ is a
relation in $S$. The identification of the two subgroup copies transports
compact containment and the quotient projection. Surjectivity of $p$
maps the space of relations onto the space of relations in $Y$. Thus the
kernel condition is equivalent to $p(f)$ being a relation in $Y$. The map
obtained by factoring through `gradeClass` is bijective and equivariant,
as checked on lifts.

When $s$ is stable and the outside action preserves the filtration,
`compareGrade_action` computes its image on a class by first acting on the
upper-step vector. In particular if $B$ on $Y$ realizes the action under
$p$, then `descended_quotient` gives $[y]\mapsto [B y]$ on $Y_U$.
