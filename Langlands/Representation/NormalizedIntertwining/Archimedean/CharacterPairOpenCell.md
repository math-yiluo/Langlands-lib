# Open-cell continuation for two determinant characters

`CharacterPairOpenCellStatement` gives an entire continuation of the boundary-regularized scalar open-cell integral over both archimedean fields. The inducing characters have the prescribed half-modulus twists and center parameters \((0,-u)\). The original integral is absolutely convergent on the indicated right half-plane.

When the lower block is no larger than the upper block, `characterPairOpenCell` uses the compact determinant-test continuation. For the other order it uses inverse transpose with a common determinant twist. Exchanging the inverse characters retains the quotient \(p q^{-1}\), so the exponent difference and the Gamma denominator agree. This gives both orders for the boundary product from Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, p. 625, using Olshanskii's determinant-test reduction in *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5.
