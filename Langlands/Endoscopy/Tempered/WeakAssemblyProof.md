# Proof of assembly and localization

`weakAssembly` proves [`WeakAssemblyStatement`](WeakAssembly.md). Membership
in the indexed multiset amounts to an index with nonzero multiplicity and
the given value. For an injective family, `Multiset.count_bind` turns the
count at a specified value into a sum with just one possible contribution.

Localizing two equal global entries and using `atU` identifies the two
prescribed local classes, hence the indices. The count formula now applies
to each of the three multiplicity vectors. Expanding the sum of the degrees
recovers the local total, since every Arthur length is one. Duality and
localization commute with replication and multiset binding. Duality fixes
each entry, so it fixes each sum. Splitting every replicate according to
$m_i=2g_i+r_i$ gives the induction formula.

Since $r_i\leq 1$, the residual sum has no repetitions and the quotient
and remainder on division by two are $g_i,r_i$. If the type disagrees,
evenness forces $r_i=0$, so the remaining blocks have the required type.
Finally every entry occurs in the full sum by positivity. For any sum on
that support the proof chooses its counts on the entries, then verifies
multiset equality by comparing counts separately on and off the support.
This also allows the empty sum. The same termwise localization formula
applies for arbitrary counts.
