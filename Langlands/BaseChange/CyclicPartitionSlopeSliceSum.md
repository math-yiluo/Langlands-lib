# Prescribed-slope order-slice traces of the compact germ representations

The compact germ expansion uses normalized inductions indexed by
partitions of \(s\) at rank \(ers\). Suppose their determinant-twist
intertwiners satisfy the signed rotation pairing at the prescribed slope,
with numerator \(k\) coprime to \(e\). Take a parahoric order-slice test
and nonnegative orders \(d_i\) on the Levi blocks of the partition.
The orders sum to the test's determinant order and satisfy
\(ed_i=k\,\mathrm{rank}(B_i)\) in every block.

`cyclicPartitionSlopeSliceSum` expresses the resulting prescribed-slope
twisted trace as `cyclicInducedSlopeSliceSum`. It applies
`cyclicPartitionGermNormalization` to use an operator induced from
column-normalized block intertwiners.
`cyclicInducedSlopeSliceTrace` then reduces the trace to the weighted
products of restricted traces. The order constraint identifies the
prescribed-slope cutoff with the compact cutoff for each block.
`cyclicJacquetCompactSlice_sum` evaluates each block trace as its
alternating compact order-slice sum.

The formula uses the normalized pairings of Waldspurger, *Intégrales
orbitales tordues sur \(\mathrm{GL}(N)\) et corps locaux proches*,
V.11 and VII.2, and the induced trace calculation of IV.4 and V.12.
