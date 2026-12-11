# Scaling in the compact order-slice sum

Let \(N=rn\) with \(r,n>0\). For a test shape of rank \(n\), multiply
every block size by \(r\) to obtain the test shape of rank \(N\).
On total determinant order \(ra\) with \(a\ge 0\),
`cyclicOrderSliceScaling` identifies the sum in the compact cyclic trace
formula at residue cardinality \(q>0\) with the cycle-length-one sum at
residue cardinality \(q^r\) and order \(a\), times \(q^{(N-n)ra/2}\).
`cyclicOrderSliceSum_eq_zero_of_not_dvd` gives zero if any test block size
is indivisible by \(r\).

For each Levi shape the surviving table and order conditions are
independent. The proof factors that contribution as the signed product
of a table count and an order sum. Division by \(r\) identifies the
divisible Levi shapes with all shapes of rank \(n\) and preserves their
number of cuts. The equivalence `tablesEquiv` and the description of
restricted shapes by positive column entries identify the table counts
with the counts in `card_scaledBinaryTables`. Dividing each table entry
by \(r\) gives the binary tables for the divided shapes. The sum of
entries in a test block shows that its size must be divisible by \(r\).

Multiplying both block orders and block sizes by \(r\) preserves the
mean order per coordinate and multiplies each weighted centered prefix
by \(r\). Thus multiplication by \(r\) gives a bijection from obtuse
order tuples of total order \(a\) to the supported tuples of total
order \(ra\). On this bijection the divided block prefixes agree with
the prefixes of the rank-\(n\) shape. Rewriting the power weight extracts
the common rank factor, while the remaining exponent is multiplied by
\(r\), giving the power of \(q^r\).

The table comparison follows the calculation at the start of
Waldspurger's VIII.2 for parahoric tests. Here the obtuse cutoff and its
weights are expressed directly in terms of block orders.
[Waldspurger, 1991, pp. 891–893](https://doi.org/10.4153/CJM-1991-049-5)
