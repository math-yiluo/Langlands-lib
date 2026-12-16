# Realizing the ramified example in the quasi-split group scheme

`Langlands.Hecke.UnitaryCongruence.refutation_of_inputs` derives `RenardIwahoriHeckeSubalgebraRefutationStatement` from the rational matrix, rank-one vertex, ramified transversal and dyadic congruence statements. The construction follows the [ramified unitary example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md). The argument first works over a general quadratic extension with the indicated arithmetic bounds, then takes the two explicit quadratic algebras in `Langlands.LocalField.DyadicCyclotomic`.

## Rational points and roots

Take the quasi-split hyperbolic plane attached to a nontrivial quadratic automorphism $c$ and a basis of the matrix algebra over the ground field $F$. `QuasiSplitUnitary.isConnectedReductive` gives the required group hypothesis. Its split diagonal cocharacter is a maximal split torus with roots $\pm2$. By `subgroups`, the minimal standard Levi and the two radicals for the identity cocharacter coincide on rational points with the diagonal, upper and lower functors. This uses the generic centralizer comparison, the identification of the empty-face unipotent with the dynamic unipotent, and the cocharacter of weight $-1$ for the opposite radical.

The rational matrix statement identifies the image with the unitary matrices and inversion with the antidiagonal conjugate adjoint. The entry conditions for the two unipotent groups amount to the corresponding triangular shapes with a free off-diagonal entry. The same coordinates give the scalar action `SplitDiagonal`. These facts realize all three subgroups in one plane.

## Arithmetic and building inputs

For the spectral extension norm, the coefficient field is proper by finite dimension. The spectral norm is invariant under $c$ and restricts to the base norm, for which the order-one uniformizer has norm below one. The equation $i^2=-1$ gives $|i|=1$. Together with $c(i)=-i$, the two congruence bounds on units and small skew elements and $0<|2|<1$ supply the hypotheses of `Plane`.

For the element $w$, the strict bounds $|2|<|wc(w)|<1$ imply $w\ne 0$. The order-one field norm gives the two representatives by the ramified quadratic transversal statement. `escaping_of_two` and `splitSection` give escape and the uniformizer bounds for the same torus. The rank-one vertex statement furnishes `HasRootVertex` for each applicable building datum. `refute` now applies.

Finally take $F=\mathbf Q_2(\sqrt 2)$, $d=2-\sqrt 2$ and $E=F[w]/(w^2-dw+d)$. In the notation of the dyadic congruence statement, $\zeta=1-w$ and $i=\zeta^2$. That statement gives all the required inequalities and equations. A finite basis of the matrix algebra is chosen by `Module.finBasis`.
