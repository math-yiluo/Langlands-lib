# The normalized block formula on a standard Levi

`blsBlockFormula` proves `BLSBlockFormulaStatement` pointwise for the
normalized Bruhat representative. For an ordered block shape and Levi
elements \(g=(g_i)\) and \(h=(h_i)\), with images \(\bar g,\bar h\) in
the ambient general linear group, the formula is
\[
\sigma_c(\bar g,\bar h)
= \left(\prod_i \kappa_i(g_i,h_i)\right)
  \left(\prod_{i<j} H(\det g_i,\det h_j)\right)
  H(\det\bar g,\det\bar h)^c .
\]
Here \(\sigma_c\) is the ambient `steinbergKPCocycle` and \(\kappa_i\)
is `steinbergKPCocycle` constructed in block \(i\) at twist zero.

The field \(F\) and commutative coefficient group \(A\) are in the same
universe. The ambient rank is positive, and each block has positive size.
The Steinberg projection has central kernel in the ambient rank and in
each block rank. The coefficient homomorphisms on the kernels send each
torus defect at \((x,y)\) to \(H(x,y)^{-1}\), where \(H\) is
bimultiplicative and satisfies \(H(x,y)H(y,x)=1\). The torus-quotient
projection is injective in each block rank. The exponent \(n\) killing
\(A\) has nonzero image in \(F\), and \(c\) is any integer.

At twist zero, `blockLeviCocycle_single` leaves only the internal cocycle
on each block, and `blsBlockRestriction` identifies that value with the
ambient value on the block's coordinate interval. For elements supported
in distinct blocks, `blockLeviCocycle_cross_ratio` and
`ambientCrossBlockRatio` give the same ratio of the mixed value to the
value in reversed order. In the order \(i<j\) the common ratio is
\(H(\det x,\det y)\) for \(x\) in block \(i\) and \(y\) in block \(j\).
The ambient calculation uses `steinbergKPCocycle_diagonal` with the
simple-coroot defect coefficients and the skew identity for \(H^{-1}\).

If a Levi element is the identity through block \(i\),
`leviEmbedding_mem_tailRange` puts its image in the full coordinate
interval after \(i\). With the tail element in the first argument and
an element of block \(i\) in the second, the ambient value is \(1\) by
`steinbergKPCocycle_separatedIntervals`. For an empty tail, this follows
from normalization. The block cocycle gives \(1\) by
`blockLeviCocycle_tail_single`.

`CentralTwoCocycle.productCocycle_eq_of_tail` uses the agreements on
individual blocks and mixed ratios to split the ratio cocycle. Descending
induction adjoins each earlier block to a product of later blocks. The
agreement on those pairs makes the splitting coincide with the normalized
section on every Levi element, so the comparison cochain is identically
\(1\). This gives pointwise equality at twist zero.

In the ambient construction, the determinant pairing multiplies the
special-linear section pullback with exponent \(c+1\). Splitting
\(c+1=1+c\) expresses the ambient twisted value as the product of its
twist-zero value and \(H(\det\bar g,\det\bar h)^c\).
`determinant_leviEmbedding_eq_prod` identifies the ambient determinants
with the products of block determinants in `blockLeviCocycle`.

Banks, Levy and Sepanski use the inverse of their Steinberg symbol in
the ordered cross-block product of Theorem 11. Their symbol is
\(H^{-1}\) in the formula above, so that product uses \(H\). Their
proof computes the two-block values in (7) and (8) and then inducts on
the number of blocks. The Lean proof uses the ratio splitting and
descending assembly described above. The additional twist applies the
Kazhdan–Patterson determinant rule to the Banks–Levy–Sepanski
representative.

- Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
  §3, printed p. 146 (PDF p. 16) for the determinant embedding and
  correction, and Theorem 11, printed pp. 156–157 (PDF pp. 26–27).
  Literature ID `banks-levy-sepanski-1999-block-compatible`, SHA-256
  `328a218c96be42f879ab31b299e260cff3932ca5cef330ab0eb7046905a5f35e`.
  [Journal article](https://doi.org/10.1515/crll.1999.507.131)
- Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 41
  (PDF p. 8) for the determinant twist. Literature ID
  `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
  `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  [Journal article](https://doi.org/10.1007/BF02698770)

`blsBlockFormula_of_finiteCoefficients` gives the same cocycle equality using the finite-exponent kernel character comparison. It requires the common torus-defect formula for the given Steinberg kernel characters.
