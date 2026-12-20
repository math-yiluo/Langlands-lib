# The two co-tempered block removals

The good-parity parameter is the multiset of pairs $(\rho,d)$ used in `NeighborSign`, with multiplicity retained. Here $d=2x+1$, $t=2y+1$, $n=2\alpha+1$ and $m$ counts $(\rho,d)$. The lengths satisfy $2\le d\le t$ and $d\equiv t\pmod 2$. `jacquetSign b ρ n d t` is the comparison sign in §7.4. It is negative precisely for $b=\rho$, $d\le n<t$ and $n\equiv d\pmod 2$, including the left endpoint and excluding the right one. These definitions and the following calculations use just the block data. No existence of a packet member or of a Jacquet embedding follows from this arithmetic alone.

* `JacquetBlocks.residualA` removes $m-1$ copies of $(\rho,d)$ and one of $(\rho,t)$ and adds $m$ copies of $(\rho,d-2)$ if $d>2$. The formal $S_0$ of Lemma 7.2.3 is omitted in `added`. When $d=t$ the two removals exhaust exactly the $m$ copies. `removedA_le` checks counts at every pair, using occurrence at $t$, so multiset subtraction is exact. `balanceA` adds back the removed multiset. For positive $m$ and multiplicity one at $t$ when $t\ne d$, `mem_residualA` proves that the support loses just $(\rho,t)$ and gains the lower block if it has positive length. If the lower block was already present the new copies simply increase its multiplicity.
* `JacquetBlocks.residualB` removes $m-1$ copies of $(\rho,d)$ and adds the same number of $(\rho,d-2)$ if $d>2$. `balanceB` proves the corresponding balance. `mem_residualB` checks that at least one copy remains when $m>0$ and that the support is unchanged if the positive lower block was already present. The oddness of $m$ and opposition of the two character values select this operation in §7.5. The counting identities need neither condition.

`dim w` sums $w(\rho)d$ over all occurrences. Taking $w$ to be the Weil dimensions gives the standard dimension. The two `dim_residual` formulas follow by applying this sum to the balance identities and simplifying with $t=d+2((t-d)/2)$ in (a). The losses are respectively

$$2w(\rho)\big(m+(t-d)/2\big),\qquad 2w(\rho)(m-1).$$

`lt_residualA` and `lt_residualB` give strict decrease when $w(\rho)>0$ and respectively $m>0$ and $m>1$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.2.3 on p. 125, the two parameters on pp. 129 and 131 and the comparison on pp. 130–132. The dimension identities are direct counts in those formulas.
