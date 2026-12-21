# Inserting the removed segments at a fixed tempered part

`JacquetInsertionStatement` is an auxiliary implication for the choice of common tempered part in §§7.4–7.5 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 129–132. Its construction uses the ordering argument of Proposition C.5.1 on pp. 177–178 with the extra doubled segments of Definition 6.4.1 on a different line. The conclusion concerns an actual injective intertwiner and is conditional on the induction and duality data below.

Write $x=(d-1)/2$, with $d\ge2$. The list `front` consists of $k-1$ copies of $[x,x]_\rho$ and one $[x,x+s]_\rho$, with $k>0$. The multisegments of the two standard modules are the retained multisegment $m$ with the same doubled segments on line $\delta\ne\rho$, and its enlargement by `front`. Both use the same tempered representation $\tau$. The condition `Below` on $m$ is that every retained segment on line $\rho$ starts strictly below $x$.

`Model` specifies the following inputs.

* The intended $Y_i$ for $0\le i\le s$ has $k-1$ negative singletons at $-x$, the segment $[-x-i,-x]$, and the singletons at $-x-i-1,\ldots,-x-s$, induced with the smaller irreducible as tail. The formal requirements are injections $Y_{i+1}\to Y_i$, an unspecified irreducible subobject of $Y_s$, and the duality and induced maps below. The identification of $Y_0$ with a concrete product is separate.
* A group automorphism fixes irreducibles under twisted smooth duality. For the family $C$ of positive inductions with tempered tail, a quotient map defining the smaller standard head induces a surjection from $C$ on `front` followed by the smaller ordered list to the twisted dual of $Y_s$.
* Adjacent segments can be exchanged in $C$ under `Line.CanSwap`, which allows different lines or containment. Ordered enumerations of the enlarged multisegment in $C$ are equivalent to the ordered standard induction for that multisegment.

These hypotheses permit comparison of a simple subobject of $Y_s$ with the head of the larger standard module. The resulting embedding into $Y_0$ uses no higher singleton when $s=0$.
