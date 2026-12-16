# Middle truncation on a nonempty open

The field $F$ is finite or the algebraic closure of a finite field, and $\ell$ is prime and different from its characteristic, as in [the global truncation problem](Basic.md).

`GenericCutStatement` asks that on every nonempty **reduced** scheme $X$ of finite type over $F$, for each $K$ in `Db ℓ X` and each integer $n$, some nonempty open $U\subset X$ admits a [middle cut](OpenClosedCut.md) for $K|_U$ at $n$. The open may depend on the complex and the cut. It need not meet every component.

`GenericReductionStatement` is the implication from `GenericCutStatement` to `MiddleTruncationStatement` in the same universe. The conclusion covers all finite type schemes, including nonreduced, empty and nonseparated ones. This implication isolates the geometric input from an internal induction on closed subsets. Nonemptiness of the open makes the closed complement strictly smaller. One can give the complement its reduced scheme structure when applying open and closed gluing. The same gluing with the empty open allows passage from the reduction to the original scheme.
