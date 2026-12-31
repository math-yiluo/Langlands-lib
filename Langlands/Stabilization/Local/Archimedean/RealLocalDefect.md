# Local representatives of the real defect

`RealLocalDefectStatement` gives the local step for the real epsilon map in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.2, printed pp. 1112–1116. It treats the regular orbital generators and
the input space `C.Q` of `RealKData`, in particular the inputs needed in
IX.8.3. It makes no claim about passage to a larger space of distributions
or extension from finite types to arbitrary input tests.

## Functions in torus coordinates

Fix Haar measures on the group, the Levi and the connected fixed torus as
on p. 1112. In a component through a semisimple point $\eta$ use coordinates
$X\mapsto\exp(X)\eta$. `Torus.difference` uses the ordinary invariant
integral and the sum of endoscopic invariant integrals on the given transfer
presentation of the orbital generator. It is the function
$$
 \varphi_{f,\tilde T}(\gamma)=I^{K\tilde G,\mathcal E}_{K\tilde M}(\gamma,f)
                                  -I^{K\tilde G}_{K\tilde M}(\gamma,f).
$$
The chart is scaled so the open ball of radius two intersected with `reg`
is the working domain. The inner ball has radius one.

For an elliptic torus `Arrangement` specifies the ambient centralizer roots,
the roots outside the Levi centralizer, the forms $i\alpha$ for its positive
imaginary roots, a `RegularCut` as in `DefectDerivativeBound`, and simple
real walls with the data of `RealWall`. The sign factor is
$$
 \Delta_\eta(X)=\prod_{\alpha\in\Sigma^{M_\eta,+}}\operatorname{sgn}(i\alpha(X)).
$$
`Extends g Y` means that $\Delta_\eta g$ agrees on the domain near $Y$
with a smooth function on an open neighbourhood of $Y$. The first conclusion
is (3), this extension at zero for the difference. It uses the following
inputs in addition to the three named statements in the signature.

* `Equations` includes smoothness, both IX.2.5 equations and comparison
  on the larger Levis. `Growth` requires finite generation over the
  Harish-Chandra image and the estimate (5) for each derivative, with exponent
  independent of $f$, on the regular part of the closed inner ball.
* `OffWalls` gives local signed extension at every point in the inner ball
  where the outside roots do not vanish. This is the equisingular argument
  for (4) on pp. 1113–1114 using V.1.3 and V.1.9. `Jumps` gives the inputs
  of `RealJumpCancellationStatement` at the simple real walls.
* `Patching` is an explicit analytic hypothesis for general functions in
  the specified arrangement. Given smoothness on the domain, `OffWalls`,
  bounds on all derivatives there in the inner ball, and matching derivative
  limits at the simple real walls, it gives signed extension at zero. This
  packages the passage to chamber closures and gluing across the real walls
  and higher codimension loci on pp. 1115–1116, including the uses of [29],
  Remark 3.2 and [76], Lemma 21 in the numbering of that volume. The geometric
  validity of the supplied arrangement and this criterion is assumed.

## Reconstruction

An `Atlas` models the tori through one point. The relation `move` records
pairs of chart points carried to each other by $m\in Z_M(\eta;\mathbb R)$
with transported torus measure and factor $c=\omega(m)$. Covariance is
required for each of the two integrals separately. For nonelliptic tori
`Descent` asks for the two expansions with common coefficients
$d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$ and equality of the terms by
induction on proper groups, as in (2) using II.1.7 and II.1.15(1).

`Reconstruction` assumes the sufficiency direction of the Bouaziz–Shelstad
characterization used on p. 1113 for arbitrary chart families satisfying
(1), (2) and (3). The resulting cuspidal class is compact in each component
and may be extended by zero on the other components. `Covers` requires that,
after any shrinking of the charts at zero, all regular generators meeting
the saturation of a sufficiently small neighbourhood be represented in the
shrunk charts. It includes a common scalar for changes of normalization or
conjugation in the orbital value and the two weighted evaluations, for every
transfer presentation.

The second conclusion is `Locus.LocalRepresentatives`. For every input
and semisimple point there is an open neighbourhood and a compact cuspidal
class $q$ with $I^{\tilde M}(\gamma,q)=\varphi_{f,\tilde T}(\gamma)$ on
these regular generators. The class need not have finite compact types.
