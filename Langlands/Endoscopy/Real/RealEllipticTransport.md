# Transport of the elliptic Lie element

In [Kaletha–Mezo, §6.9, (6.9.3)–(6.9.4)](https://arxiv.org/abs/2605.06922v1) one may choose any complex group element $h$ carrying the generic Lie element to the specified Weyl translate. `EllipticTransport` derives the corresponding calculation in the signed plane model of the real even orthogonal group. Both charts here refer to the same real quadratic space. The comparison uses its given real structure.

## The operator and its centralizer

For the paired coordinates $A_E$ of a complex chart $E$ and a list of real weights $k$, `parameter E k` is the operator

$$X_E=A_E^{-1}\operatorname{diag}(-i k_j,i k_j)A_E,$$

where we append a zero weight on the last plane. The signs and ordering are those of `EllipticAxes.frequency`. `in_split_basis` identifies $X_E$ after the change of basis $C_r$ with any matrix whose action on the frame $C_r A_E^{-1}$ is given by that diagonal.

For strictly decreasing positive $k$, `centralizes` assumes `RealEllipticToralStatement`. In the paired coordinates, a special isometry commuting with $X_E$ has determinant one, preserves the cross pairing and commutes with the diagonal matrix. The toral centralizer calculation and `diagonal_form` identify it with a unique rotation. This also treats the two zero axes.

## Choice of the transporter

Given a target chart $F$ and signed permutation $w$, `Moves` requires $gX_E=(n_F(w)X_F n_F(w)^{-1})g$, where $n_F(w)$ uses the parity correction on the last plane. Let $D=A_F^{-1}A_E$. Chart transition commutes with taking the chosen signed lift, so `canonical` gives the transporter $D n_E(w)$. If $D$ is special, `all_moves` uses the Weyl assertion for specialness of the lift and applies the centralizer calculation to $(D n_E(w))^{-1}g$. Thus every special transporter is uniquely $D n_E(w)E.\mathrm{rotate}(a)$.

If $F$ realizes a real twisted element $\delta$ with compact coordinates $u$, `special_target` uses the complexification assertion to arrange the required orientation without changing $u$ or the plane signs. If $\det D=-1$, conjugate the target chart by $\delta$. This reverses orientation since $\det\delta=-1$. The transition on real vectors is $\delta$ itself, so the conjugated chart still realizes $\delta$.

## Twisted invariant

For source and target signs $s,t$, `evaluate` proves existence of a special transporter and uniqueness of the representing cycle for each such transporter. Its class is the comparison class of $(w^*t/s,w^*u|_{\mathrm{Fin}(m)})$. For every normalized pairing, dual signs $r$ and natural exponents $b$ vanishing on the final plane, the inverse parameter class evaluates on this cycle as

$$\left(\operatorname{signLabel}(w^*t/s)(r)\,\chi_b(w^*u)\right)^{-1}.$$

These follow from `class_lift` and `pairing_lift`, which remove the rotation by a coboundary. This calculation concerns the cohomological term in (6.9.4). The representation-theoretic identification and the exterior sign in that formula are separate ingredients.
