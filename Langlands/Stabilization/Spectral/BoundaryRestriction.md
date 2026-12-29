# The norm-one boundary model for an arbitrary Levi

`BoundaryRestrictionStatement` concerns the discrete inducing Hilbert spaces
used for the proper terms of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1204–1205. It gives an internal
comparison of two realizations with the half-modulus normalization of
`InducingParabolic`.

For $P=MU$ with Levi embedding $j:M\to G$, take a fundamental domain in
$M(\mathbb A)^1$ for the left action of $M(F)$. Use restricted Haar measure
there and Haar probability on the Iwasawa compact $K$. There is a unique
continuous complex linear map $T$ from the completed discrete induced space
into $L^2$ of this product such that every continuous normalized section
$\varphi$ representing $x$ satisfies
$$
  (Tx)(m,k)=\varphi(j(m)k)\qquad\text{almost everywhere}.
$$
A single real number $C>0$ satisfies
$\langle x,y\rangle=C\langle Tx,Ty\rangle$ for all vectors. The scalar
allows the Haar and split-coordinate normalizations of `inducedL2Measure`.

The comparison extends `exists_boundaryPairing` and the compact quotient
case of `exists_boundaryRestriction` in `InducedBoundaryMap`. Its basis is
the factorization of the weighted squared norm over the positive split
component and the norm-one subgroup. It requires no compactness of the
norm-one Levi quotient. A constant term must still represent a vector in
the inducing space before this statement applies to it.
