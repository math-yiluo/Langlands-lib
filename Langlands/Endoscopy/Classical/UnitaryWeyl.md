# The unitary Jacquet representative

In `Langlands.Endoscopy.QuasiSplitUnitary`, `long E lab hm hr` is the Tits lift of the product $w_0^G w_0^M$ for any monotone self-dual labelling of $d$ coordinates. The coefficient field is a `PadicField`. Membership in `groupOf σ d` uses any involutory field automorphism over a subfield. The calculation takes place in the absolute general linear group before descending the full product.

## Pinning and sign

The upper triangular Borel, diagonal torus and matrix units $E_{i,i+1}$ are the absolute splitting of AGIKMS A.3. In zero-based coordinates the rank-one lift for $j=i+1$ is

$$(1+E_{ij})(1-E_{ji})(1+E_{ij}).$$

This follows the positive, negative, positive order and the middle minus sign of §1.7. `simpleLift` uses `Matrix.transvection`. `lift_swap` proves equality with `NormalizedIntertwining.titsLift` of the adjacent swap. There is precisely one inversion, $(i,j)$, so the two columns go to $-e_j$ and $e_i$ respectively. The proof multiplies the three transvections on these columns and on the complementary coordinates.

`lift_reduced` proves for each permutation $w$ the existence of a word in adjacent swaps with product $w$, length its inversion count and product of `simpleLift` matrices equal to `titsLift E w`. The induction removes a right descent, decreasing the inversion count by one, and uses `titsLift_mul_of_length_additive` to append the final factor. Thus the signs come from the specified pinning, including for the simple root fixed by reversal when $d$ is even. The constituent absolute simple lifts need not themselves be rational points.

## From the two reversals to the integral matrix

The longest absolute permutation is reversal, and the longest Levi permutation is reversal within each interval. `leviLongest` uses `SelfDualBlocks.blockReverse`, which preserves labels by `lab_blockReverse`. `leviLongest_strictAntiOn` checks decreasing order inside each block. `longPerm_eq` identifies their product $w$, with the Levi reversal acting first. `longPerm_inversion` proves that the inversions are exactly the pairs with strictly increasing labels. In particular positive Levi roots retain their order. If $b(j)$ denotes `blockEnd lab j`, the number of coordinates with label at most that of $j$, then

$$t(w)e_j=(-1)^{d-b(j)}e_{w(j)}.$$

Indeed `long_exponent` counts the entries in the strictly later blocks, and `long_entry` applies the general signed column formula `lift_entry`. This lifts the product permutation directly, with no multiplication of potentially non-length-additive lifts.

`long_mem_groupOf` uses `TwistedGL.glTwist_titsLift`. The twist of the Tits matrix lifts the permutation conjugated by reversal. Since $w$ commutes with reversal, the matrix is fixed, and `mem_groupOf_iff_fixed` gives the isometry equation. For even $d$ the signed Gram matrix is skew and for odd $d$ it is symmetric. No extra middle factor is used in either case. `long_isReversing` gives the support of the matrix and its inverse on opposite labels. `long_mem_integral` applies `NormalizedIntertwining.titsLift_mem_integralSubgroup` over any subring, in particular over the valuation ring, even with residue characteristic two.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7 pp. 23–24 (Tits lifting and rank-one formula on p. 24), §1.8 p. 27 (product of longest elements), A.3 p. 142 (unitary splitting), `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The column formula and its proof are derived from this splitting and the Library's inversion counts.
