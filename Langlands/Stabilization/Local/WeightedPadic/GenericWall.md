# Generic transition operators

Fix a base chamber $T$. The relation `Between T P Q` means that a root with the same sign at $T$ and $Q$ has that sign at $P$ as well. For neighbors $P,Q$ with wall normal $v$, `between_adjacent` chooses the ordering with $P$ on the base side. Indeed at a regular vector of $T$ the pairing with $v$ is nonzero since $v$ is a restricted root. Its sign determines which of $P,Q$ agrees with $T$ on all roots parallel to $v$. The other roots have the same sign at both neighbors.

`generic_wall` works with this ordering. It uses the assumed standard intertwining theorem via `exists_wall` in both directions, giving adjacent operators $A,B$. Intersect their dense open sets with the simultaneous regular set for the base pairs. Apply the assumed composition identities to the two galleries $T,P,Q$ and $Q,P,T$, with fixed measure factors $c,d$ in the convention

$$
 A(x)J_P(x)=c J_Q(x),\qquad J'_P(x) B(x)=d J'_Q(x).
$$

Take $s$ and $t=s+\operatorname{shift}(l)$ in the intersection with $l(v)=0$. The adjacent operators have equal values at $s,t$. By the assumed return law there is an endomorphism $Z$ of the base space satisfying $B(s)A(s)J_P(x)=J_P(x)Z$ for $x=s,t$. Thus at both points the forward maps differ by the left factor $c^{-1} A(s)$, and the return products by the right factor $d^{-1}c^{-1} Z$. This is `CommonTransition`. It requires no scalar action by $Z$.
