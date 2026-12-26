# Residue degree bound for the diagonal covering

Let $Q$ be a closed point on one of the covering charts, with residue field $l$. Write $d$ for `closedDegree`, the degree over the finite ground field $k$ of the residue field downstairs. The lower residue field is finite by the arithmetic Frobenius property. Its cardinality is $|k|^d$, and $d$ is positive.

Write $\xi$ for the deck Frobenius at $Q$. The action of $\xi$ after reduction is the $d$th power of the $k$-arithmetic Frobenius on $l$. Iterating this relation on representatives modulo $Q$ shows that the $d\operatorname{ord}(\xi)$th power of the $k$-arithmetic Frobenius is trivial. Since this Frobenius has order $[l:k]$, we get
$$
[l:k]\mid d\operatorname{ord}(\xi)\mid dn,
$$
where $n$ is the order of the cyclic deck group. This is the bound used for local coordinates of the diagonal cover. Indeed any finite extension $L$ of $k$ with cardinality $(|k|^d)^n$ has degree $dn$, so the finite field embedding criterion supplies a $k$-embedding $l\to L$.
