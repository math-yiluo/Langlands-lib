# Vanishing of the two projections of a central cocharacter

`sl2ProductElliptic` proves `SL2ProductEllipticStatement`. It applies the central cocharacter criterion for the example of Kottwitz's elliptic setting described in `SL2ProductElliptic`.

Write $E=F[\eta]/(\eta^2-d)$ and $T_E$ for its norm-one group. Since $d$ is a nonsquare and the characteristic is zero, $E$ is a finite separable field extension. `WeilGm.normOneAnisotropy` and `IsAnisotropic.cocharacter_eq_zero` show that all $F$-cocharacters of $T_E$ vanish. Affineness follows from the torus structure of the norm kernel.

The first projection of a central cocharacter of $T_E\times SL_2$ therefore vanishes. To treat the second projection, evaluate it on a test scheme. Commutation with every point of the form $(1,y)$ puts its value in the center of the group of special linear matrices over the global functions. Such a matrix is scalar. It is the multiplication matrix of a scalar in the quadratic algebra, whose norm is the determinant, hence one. The point equivalences in `EllipticSL2.Scheme` put this projection in the range of the torus embedding on every test scheme.

The general lemma `central_eq_zero_of_range` uses `SubgroupFunctor.IsRepresentedBy.liftOfLE` to factor the second projection through this monomorphism. Its lift vanishes by the same anisotropy result. The product projections determine the original cocharacter, which is therefore trivial.
