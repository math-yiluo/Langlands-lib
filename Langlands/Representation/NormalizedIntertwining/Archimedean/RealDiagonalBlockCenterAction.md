# The trace-corrected center on block intertwiners

Take a representation \(R\) of the complexified Lie algebra of the real block \(p\) and a representation \(G\) of the product of the matrix Lie algebras. Let \(j\) denote inclusion of the block in ordinary matrix coordinates and \(a(X)\) its matrix trace multiplied by the spectral parameter plus the block half exponent. Suppose the linear map \(f\) satisfies
\[
   G(jX) f(v)=a(X)f(v)+f(R(X)v).
\]
`RealDiagonalBlockCenterActionStatement` asserts that for every block central element \(z\), the action of `realDiagonalBlockCenter B s p z` on \(f(v)\) is the image under \(f\) of the action of \(z\) on \(v\).

This is the action counterpart of the character formula in `RealDiagonalBlockCenter`. Compose the lifted action of \(G\) with the block inclusion, negative character shift and change to ordinary coordinates. By `shift_ι` its value on a generator is \(G(jX)-a(X)\operatorname{id}\). The hypothesis therefore gives the intertwining identity for generators. Lift an arbitrary element of the enveloping algebra to the tensor algebra and use induction on scalars, generators, products and sums. Restriction to the center gives the stated result.
