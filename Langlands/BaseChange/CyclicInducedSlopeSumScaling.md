# Scaling the finite sum for the induced prescribed-slope trace

`cyclicInducedSlopeSliceSum` sums the products of the block compact
order-slice sums over the minimal representatives and multiplies by
the half-modulus weight. Let \(B,C\) be shapes of rank \(n\), let
\(r>0\), and let \(d_i\) be the nonnegative orders for \(B\).
`cyclicInducedSlopeSumScaling` compares this sum at \(B,C\) with
cycle length one and residue cardinality \(q^r\) to the sum at
\(rB,rC\) with cycle length \(r\), residue cardinality \(q\), and
orders \(rd_i\). For \(q>0\), the latter is the former multiplied
by \(q^{(rn-n)r\sum_i d_i/2}\).

The proof removes terms with an indivisible restricted block using
`cyclicOrderSliceSum_eq_zero_of_not_dvd`. The table correspondence
then identifies the surviving representatives and the scaled shapes.
`cyclicOrderSliceScaling` supplies the comparison in each block.
The product of its residue powers combines with the upper
half-modulus weight to give the lower weight times the displayed
power, independently of the representative.

The finite sum uses the induced trace decomposition and divisibility
of table entries in Waldspurger, *Intégrales orbitales tordues sur
\(\mathrm{GL}(N)\) et corps locaux proches*, IV.4 and V.12.
