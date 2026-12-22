# Centered twists and the mixed Arthur plane

The mixed row in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Corollary 4.5.3 and §7.6, has Arthur
length two. `Shape.rowLabel_source` computes its ordinary GL label from
the label of the base. It assumes a supercuspidal correspondence $c_0$
with `IsSupercuspidalCorrespondence` and `rowLabel c₀ x.base = {Δ}` for
the given `Shape` $x$ of $A$. Its conclusion is

$$
\operatorname{rowLabel}_{c_0}(A)
  = \operatorname{spehSegmentMultisegment}(\Delta,2).
$$

The calculation is derived from the trace identity of `Shape`. Inserting
the Artin diagonal in the Arthur coordinate multiplies the associated
trace of the base by $\nu_A(w)^{1/2}+\nu_A(w)^{-1/2}$. This follows by
writing the diagonal explicitly in the standard two-dimensional
representation. The trace identity holds at every Deligne argument.

More generally `artinStringTrace k` sums the powers of the positive Artin
norm with exponents $(k-1)/2-i$ for $0\le i<k$. `artinLabel_string`
assumes a positive-rank L-representation with label $\{\Delta\}$ and a
second L-representation whose trace is the first trace multiplied by
this sum. The scalar matrix twist gives a sum of traces, so
`artinLabel_sum` and `artinLabel_twist` give a sum of singleton labels.
Summing the singletons gives exactly the multiset of the $k$ centered
twists, counting all occurrences. Taking $k=2$ proves the source formula.
