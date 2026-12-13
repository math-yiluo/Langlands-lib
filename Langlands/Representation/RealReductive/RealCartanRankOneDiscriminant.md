# Weyl discriminant in rank-one wall coordinates

Let $b$ lie on a wall of a theta-stable Cartan where exactly one real root pair has character value one. Use the corresponding split triple $H,E,F$ and write
$$
Y=z+uE+vF+yH, \qquad q=uv+y^2,
$$
with $z$ in the common root kernel. `rankOneWallVector` is this displacement. The calculation relates the group discriminant to the Jacobian used for descent near a wall, for the comparison of Cartan germs in Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–436.

The split triple supplies a coroot on which the real root takes value two, so the common kernel has codimension one in the Cartan algebra. In the fixed algebra at $b$, the common kernel is central. Transporting the bracket through `expChartFixedLieEquiv` therefore identifies the adjoint endomorphism with the direct sum of zero on this kernel and `rankOneAdjointMatrix` on the three triple coordinates. `fixedDiscriminant_rankOneWall` applies the matrix calculation when $q\ne0$. The kernel and range are complementary, the kernel has dimension equal to the Lie algebra rank, and the characteristic coefficient in this degree is $-4q$.

Assume the Harish-Chandra class and the splitting of the conjugation difference at $b$. For any linear chart normalization $L$, let $M$ be the block normalization of `HarishChandraExponentialSliceJacobian` and let $\sigma_L$ be the exponential slice density at zero orbit coordinate. Then `abs_weylDiscriminant_rankOneWall` gives
$$
|\det(L^{-1}M)|\,|D(b\exp Y)| = 4 |q|\,\sigma_L(Y) \qquad (q\ne0).
$$
Indeed `HarishChandraExponentialSliceDiscriminant` factors the absolute shifted characteristic coefficient into the slice density and the absolute fixed-algebra coefficient. `ExponentialComparison` identifies the group exponential, and `WeylDiscriminantRank` identifies the coefficient in the degree computed above with the Weyl discriminant.
