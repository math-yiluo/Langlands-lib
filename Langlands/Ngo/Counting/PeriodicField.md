# Descent of periodic scalars

`Langlands.Ngo.Counting.PeriodicFieldStatement` is an algebraic step in comparing unramified cohomology with Frobenius twists in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145.

Let $K/F$ be Galois, $I$ a normal subgroup of its Galois group, $U=K^I$ and $\mathrm{Fr}$ a lift as in `IsFrobeniusLift`. Suppose an $F$-embedding $j:U\to E$ intertwines the restriction of $\mathrm{Fr}$ with an $F$-automorphism $\sigma$ of $E$. Assume that every $\sigma$-fixed element of $E$ lies in the image of $j$.

For every positive integer $n$, the elements of $E$ fixed by $\sigma^n$ are exactly the images of the elements of $U$ fixed in $K$ by $\mathrm{Fr}^n$. In particular one can recover the periodic coordinates in a larger field using algebraic coordinates. The intended larger field is a completion of the maximal unramified extension. The assertion is conditional on descent for $n=1$ and requires no topology or algebraicity assumption on $E/F$.
