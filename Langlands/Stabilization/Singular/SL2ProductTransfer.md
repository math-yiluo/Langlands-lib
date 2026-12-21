# Signed transfer for a rank-one factor times the identity

Let $F$ be a number field, $S=SL_2$, $T$ the norm-one torus of $F[\eta]/(\eta^2-d)$ for $d$ nonsquare, and $z\in T(F)$ with nonzero coefficient of $\eta$. Write $x=(e(z),1)$ in $S\times S$ and $y=(z,1)$ in $T\times S$. Here $e$ is the quadratic multiplication embedding.

`SL2ProductTransferStatement` compares the adelic orbital sums of product tests in determinant coordinates, as a specialization of the comparison in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, p. 393, (9.3.1). It uses the following rank-one data from `Stabilization.Elliptic.SL2.Determinant`. An `SL2.Labels z` identifies the adelic classes over $e(z)$ with the idelic norm quotient by taking the determinant of a transporter. The coefficient $\chi(a)$ is `SL2.sign d` on this label, the quadratic Artin sign. The statement is conditional on the labelling and the rank-one signed transfer relation.

The matching fibre over $y$ has just the diagonal adelic class. On the ambient side adjoining one gives an equivalence $E$ on the adelic fibres. A family $r_a$ representing the rank-one classes gives the representatives $(r_{E^{-1}b},1)$ of the product classes $b$. Take s-finite quotient measures $\nu_a$ on the first orbital quotients. The second quotient has unit mass, so the product measure is `centralProductQuotient`. In these coordinates, if

$$\sum_a \chi(a) O_{r_a}(f)=h(z),$$

then

$$\sum_b \chi(E^{-1}b) O_{(r_{E^{-1}b},1)}(f\otimes g)=h(z)g(1).$$

The point in $h$ is extended to the adeles. Both sums use `HasSum`, and individual integrals use the total Bochner integral. The result transports the given rank-one sign and convergence to the product. It makes no independent identification of that sign with an abstract obstruction pairing, and no claim of existence of a transfer for a given test. The second coordinate is central in both groups, while $x$ is noncentral in the ambient group. Thus this evaluation on the matching side is relevant even with the omission in §9.5.
