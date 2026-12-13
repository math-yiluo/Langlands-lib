# The contracting diagonal in the reflection subgroup

`SimilitudeModel.contractingDiagonal_mem_reflection_closure` expresses the
diagonal with entries \(\pi^{\operatorname{rev}(i)-i}\) as a product of the
finite and affine Iwahori reflections. It assumes that the scalar image of
\(\pi\) has discrete valuation \(\exp(-1)\) in every factor.

The proof works with monomial matrices in the image of the reflection subgroup.
On a fixed factor, the adjacent swaps away from the center are paired with
their reversals. The central swap uses the two-coordinate or three-coordinate
calculation according to the rank. On an exchanged pair of factors, adjacent
swaps on one factor determine their reversals on the other. Conjugating the
central swap by these adjacent swaps reaches each mirror pair of coordinates.
The finite endpoint swap multiplied by the affine endpoint swap gives the
diagonal exponents \(1,-1\) on that pair. The adjacent swaps transport this
diagonal to the other mirror pairs. Summing the exponents with one term per
coordinate pair and per factor orbit gives \(\operatorname{rev}(i)-i\).

This is the translation calculation for the reflection argument in
Casselman, *The unramified principal series of p-adic groups I*,
Compositio Mathematica 40 (1980), Proposition 1.2. The matrix calculation
constructs the particular translation used for the Borel Jacquet module.
