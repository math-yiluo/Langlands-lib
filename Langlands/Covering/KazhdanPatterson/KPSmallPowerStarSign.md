# Limiting quadratic signs above an invariant neighborhood of one

Let $F$ be a characteristic-zero nonarchimedean local field with a primitive $n$th root of unity, for $n$ positive and even. Let $r>0$.

`kpSmallPowerStarSign` proves `KPSmallPowerStarSignStatement`. There is a neighborhood $W$ of $1$ in the matrix algebra such that if $s\in\mathrm{GL}_r(F)$ and $s^n$ belongs to the closure of the conjugates of $W$, there is a constant sign for all $g$ sufficiently close to $s$ with $g^n$ regular semisimple. This sign may depend on $s$.

This internal extension of `kpTorsionStarSign` uses the open set of units admitting such a sign. This set contains every root of one. By `kpSmallPowerDomain`, all roots of elements in some neighborhood $V$ of one have conjugates in that open set. The domain supplied by this lemma is stable under conjugation. Apply `kpInvariantClopenAtOne` inside the union of the conjugates of the interior of $V$ to obtain $W$. Its closed conjugation saturation therefore still has all its roots in the domain. Finally `kpStarSignGerm_conj` pulls the limiting sign back by conjugation using invariance of both regularity and the sign.
