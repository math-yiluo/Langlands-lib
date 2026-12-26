# Partition by central twists of the Levi datum

Consider a lift coset $s_M M_*$ with $M_*\le M$, using $M$ for the original comparison centre. Let $R$ refine the ambient quotient by a subgroup $A$ and let $U\le M$ be the original lower subgroup of `TraceCenters`. The type `Twist` is $M/U$. The map `twist` takes a fine elliptic class represented by $s_M x$ to the class of its chosen multiplier $x$ modulo $U$.

When $A\le U$, `twist_mk` proves that any other multiplier in $M$ gives the same answer. Indeed, equality of the classes modulo $A$ implies that the quotient of the multipliers belongs to $A$, hence to $U$. By `twist_eq_iff` the fibre over $zU$ consists precisely of the fine elliptic classes represented by $s_M z u$ for some $u\in U$. This describes the partition used to average the twisted data in the proof of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorem 15.18.

For `average`, suppose $M\le M'$ and the elliptic lifts form a finite type. The finiteness assumptions of `TraceCenters` make $m=[M:U]$ finite and positive. If a function on the twists is constantly $a$ and its value at each twist is the sum of a function $f$ over the corresponding fibre, then
$$a=m^{-1}\sum_{s\in R.\mathrm{Fine}} f(s).$$
The proof regroups the finite sum by the twist map, computes the sum of a constant on $M/U$, and divides by $m$. The averaging step only needs a map, so it also holds for the chosen representatives without the containment $A\le U$. Both trace hypotheses remain explicit.
