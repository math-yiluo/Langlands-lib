# Continuity in the vector after analytic continuation

AGIKMS v3, §1.8, p. 27 uses holomorphic continuation of Jacquet evaluations. When passing from compact-finite vectors to smooth sections one needs continuity in the section itself. The following auxiliary argument separates that issue from existence of the continuation.

Let $E$ be a barrelled complex topological vector space with its additive uniformity. Let $F_z$ be algebraic linear forms on $E$, and suppose $F_z(v)$ is analytic in $z$ on a connected open set $D$ for every $v$. If the forms are continuous for $z$ in a nonempty open subset $A$ of $D$, then `ContinuousForms.propagate` gives continuity for every $z$ in $D$.

`jet` iterates difference quotients on the open set of continuous evaluations. Each pointwise limit is a continuous linear form by the Banach–Steinhaus consequence `continuousLinearMapOfTendsto`. `disk` then applies the same result to Taylor partial sums. On a disk contained in $D$, centred at a point with a neighbourhood of continuous forms, these sums converge on every vector by the complex Taylor theorem.

Let $U$ be the interior of the set of continuous evaluations, intersected with $D$. Given a point of its closure in $D$, take a disk about that point lying in $D$. A point of $U$ within half the radius is the centre of a disk of half the radius which contains the original point and lies in $D$. The disk argument places the point in $U$. Thus $U$ is relatively closed as well as open in $D$, and contains $A$.
