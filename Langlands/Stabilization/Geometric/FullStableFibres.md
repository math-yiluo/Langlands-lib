# Tests by finite geometric fibres on the full product

The unstable intersection in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–40, is formed before restriction to the central height domain. The regular stable test here is the sum over rational conjugacy classes of a fixed local geometric class. The quotient measures are prescribed by a Haar family. Only vanishing is used, so a nonzero common discriminant factor on a fibre has no effect.

`measuredPlaces` includes the measure itself in the index of each strongly regular point on every local component. It uses `measuredArch` and `measuredFinite` for convergence. `measuredIndex_argument` and `measuredIndex_value` recover the specified point, measure and actual orbital integral.

A `HaarFamily.Fibre` consists of a point regular modulo the central torus, a finite list with one representative of each rational class in its regular geometric fibre, and a compatible quotient measure for each representative. All such presentations are allowed independently at the different places. `fibre_of_occurs` supplies a presentation for every point occurring in a global regular stable class under the regular image condition. No assertion of finiteness of arbitrary local Galois cohomology sets is needed or proved here.

`fibreRows` sums the unit rows at the measured indices. `fibre_value` identifies its action with the local sum `stableSum`. For local maps preserving the underlying functions the following conclusions hold.

* `fibreValues_product` computes a pure product by the product of those sums.
* `fibreValues_sum` expands the rows on the span. It suffices to check the identity on products, where it follows from finite distributivity. By `measuredValues_integral` each summand converges and `fibreValues_integral` computes the result using the unrestricted centralizer quotients with the product measures.
* `twoPlaceZero_inf_fibres` identifies the intersection of the two-place space, the local constraints and the common kernel of these full sums with the span of the corresponding products having a place where every local fibre sum vanishes. The proof uses `twoPlaceZero_inf_rows` and the local class equality test.

The result distinguishes the independent local choices from the tuples obtained after imposing the height constraint. Compatibility of a Haar family with a given stable distribution basis is a separate normalization question.
