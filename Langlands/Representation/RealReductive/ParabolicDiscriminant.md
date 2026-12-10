# Weyl discriminant of a Levi element

Let \(z\) be in the Levi subgroup \(L=Z_G(A)\) of a parabolic pair, and let
\(\mathfrak n\) be its nilradical. The linear equivalence
`ParabolicPair.leviNilradicalDecomposition` identifies the ambient Lie algebra
with \(\mathfrak n\oplus\mathfrak l\oplus\mathfrak n\), using the dagger map on the
last summand. The positive, zero and negative eigenspaces of
\(\operatorname{ad}(H_0)\), for the defining split element \(H_0\), give the three
summands.

The summands are stable under \(\operatorname{Ad}(z)\). On the last copy of
\(\mathfrak n\), the action is \(\operatorname{Ad}(\theta(z))\), where \(\theta\)
is the Cartan involution. Its adjoint for the nondegenerate involution trace
pairing on \(\mathfrak n\) is \(\operatorname{Ad}(z^{-1})\). Thus
`ParabolicPair.charpoly_adjointDifference_levi` factors the characteristic
polynomial of \(\operatorname{Ad}(z)-I\) into the Levi factor and the
characteristic polynomials of \(\operatorname{Ad}(z)-I\) and
\(\operatorname{Ad}(z^{-1})-I\) on \(\mathfrak n\).

For connected real points the coefficient index for the ambient discriminant
is the Lie algebra rank. Multiplication of \(z\) by powers of \(\exp(H_0)\)
preserves the adjoint action on \(\mathfrak l\), while the inverse adjoint action
on \(\mathfrak n\) tends to zero. The two nilradical factors therefore have
nonzero constant term for a sufficiently large power. The ambient lower bound
on the first nonzero coefficient then gives the same lower bound for the Levi
factor at \(z\). A small exponential of a Lie-regular element in a Cartan
containing \(\mathfrak a\) attains this bound in the identity component of \(L\).

Taking the rank coefficient of the factored polynomial gives the Levi
discriminant times the two constant terms. In absolute value these terms are
the determinants on \(\mathfrak n\). The identity
\(\operatorname{Ad}(z)-I=-\operatorname{Ad}(z)(\operatorname{Ad}(z^{-1})-I)\)
and `ParabolicPair.nilradicalDet_sq` give
\[
 |D_G(z)|^{1/2}
 = J(z)\,e^{\rho(H(z))}|D_L(z)|^{1/2},
 \qquad
 J(z)=\left|\det\!\left(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I\right)\right|.
\]
This is `ParabolicPair.sqrt_abs_weylDiscriminant_levi`.
