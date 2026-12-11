# Prefix exponents of cyclic Steinberg Jacquet tables

In the Jacquet table of Waldspurger 1991, III.5, a cell of size \(k\) following a prefix of size \(b\) in a row of length \(n\) contributes \(k((n-k)/2-b)\) to the scalar exponent of its target block. Twice this number is \((b+k)(n-b-k)-b(n-b)\). Summing over the source rows gives the difference between consecutive prefix exponents.

`cyclicJacquetTablePrefix` recovers the prefix exponents inductively, starting with the empty prefix. Once a prefix includes every block its exponent stays constant. The sum-of-squares criterion in `cyclicJacquetBalancedTable_unique` then identifies the table whenever the block exponents agree with the equal-row table.
