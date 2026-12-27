# Quotient volume in a complex root basis

This identifies the quotient measures for the two planar charts used in the smooth rank-one integral of AGIKMS Appendix A.6. It uses a basis comparison at finitely many group elements.

Let $f$ be a continuous homomorphism from the additive complex plane to a unipotent radical. `radicalPlane` proves that $z\mapsto\log f(z)$ in nilradical coordinates is real linear. Restricting to each real line and applying `radical_line` gives homogeneity. For two vectors, all the exponentials of real multiples of their logarithms commute by additivity of $f$. Differentiating the commutation identity in each variable gives commutation of the logarithms in the ambient algebra. Exponentiation of the sum then proves additivity by injectivity of the radical exponential.

`ComplexCoordinate` requires a real orthonormal basis $c$ of $\mathbb C$ whose images under $f$ are the exponentials of the specified inversion basis $b$. The linear equivalence sending $c$ to $b$, followed by inclusion into the nilradical, agrees with the logarithm on the basis and hence everywhere. Thus ordinary planar Lebesgue measure maps to the basis Haar measure in these linear coordinates. Passing through the exponential and the quotient gives `ComplexCoordinate.volume_map`.

The real dimension is two, so [`ComplexTate.measure`](../../LocalFactor/Archimedean/ComplexTateZeta.md), twice planar Lebesgue measure, gives `rootVolume` with scale $\sqrt 2$ per real coordinate. `RootMap.measured_complex` applies this argument to the lower and negative upper coordinates of the complex root homomorphism, using their respective basis comparisons. The real orthonormal bases may differ on the two sides.
