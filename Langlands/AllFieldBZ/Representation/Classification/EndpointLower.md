# A lower bound along a diagonal ray

Fix a nonempty proper subset $S$ of the coordinates, put $P=|S||S^c|$, and let $g$ act by a uniformizer on $S$ and by one on the complement. This module adapts the arguments of `ProductLeviNecessityCells` and `ProductLeviSquareIntegrableExponent` to one general linear group over a local field of either characteristic.

For an open subgroup $K$ of the integral group, choose a depth $t$ so all unipotents with entries of depth $t$ on $S\times S^c$ lie in $K$. Use $m$ residue digits in each of these entries, starting at depth $t$. This produces $q^{mP}$ translates $u g^{m+t}K$ with disjoint images modulo the center. Indeed, equality in the quotient forces the entries to agree modulo depth $m+t$, which recovers all the digits. The valuation comparison on the two nonempty diagonal parts also forces the powers to coincide, so different $m$ give disjoint images. `cells_sum_lower_bound` sums the resulting lower bounds over finite ranges.

In `strict_of_coefficient` a matrix coefficient fixed on both sides by $K$ has values $\lambda^M c$ on $g^M$, with $c\ne0$ and $|\lambda|=q^{-P/2}|z|$. In the integral of its squared norm the translate count cancels $q^{-mP}$. If $|z|\ge1$, each layer contributes at least the same positive constant, since the image of $K$ is open and nonempty. This contradicts square-integrability modulo the center.
