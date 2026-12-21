# Proof of the critical enumerations

`Langlands.Endoscopy.Tempered.criticalLabels` proves `CriticalLabelsStatement`. The proof constructs a bijection with the entire set of constituents before restricting it to the active coordinates.

For the regular case use the predicate that the multiplicity equals two. Enumerate the subtype satisfying the predicate and its complement separately, and join them with `finSumFinEquiv` and `Equiv.sumCompl`. Counting this equivalence gives $r=q+m$ with $m$ the size of the complement. On the first summand the resulting index is below $q$, and on the second it is at least $q$. The pattern supplies a double, hence $q$ is positive. Every constituent is active. Reduction of multiplicity modulo two gives zero on the initial segment and one on its complement, as specified by `odd1`.

For either exceptional pattern, start with a bijection from `Fin r` and postcompose with a transposition sending its first value to the distinguished constituent. A good single or triple is active and has central bit one. In the triple case this covers every position, giving `odd3`. In the opposite-type double case the first position is inactive. Bijectivity identifies the active indices exactly with the images of the remaining positions. Restriction to this subtype is injective and gives `odd2`, including when the subtype is empty.
