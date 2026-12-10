# Reordering centered cyclic Steinberg products

Let \(F\) be a \(p\)-adic field and let \(\zeta \in \mathbb C^\times\)
satisfy \(|\zeta|=1\). Suppose the centered cyclic Steinberg induction
has ambient rank \(rbs\), with \(r,b>0\), and every outer block has
rank divisible by \(rb\). The quotients are the parts of a partition
of \(s\). `cyclicSteinbergPartitionReordering` gives a
\(\mathrm{GL}_{rbs}(F)\)-equivariant complex linear equivalence between
the normalized product and `partitionSteinbergProduct` for that
partition.

The proof uses the multiset of divided block sizes to match each
original block to an occurrence of the same size in the sorted
partition. Each block contains \(r\) Steinberg factors of the same
rank with parameters \(1,\zeta,\ldots,\zeta^{r-1}\).
Normalized induction in stages gives the flattened products. The
matching of the outer blocks preserves the cyclic coordinate, so
the flattened factors match in both rank and parameter. Each
\(\zeta^j\) has modulus one, so
`unramifiedSteinbergProduct_iso_iff` gives their equivalence.

Waldspurger uses the uniformizer value of the unramified character of
order \(r\) for \(\zeta\) in §III.3 and the slope denominator \(e\) for
\(b\) in §III.4.
[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*](https://doi.org/10.4153/CJM-1991-049-5)
