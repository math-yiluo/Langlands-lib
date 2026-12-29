# Uniform realization from irreducible inducing tests

`UniformTraceImageStatement` isolates the realization direction in the first
form of the twisted Paley–Wiener theorem. Its source is J.-L. Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2,
`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`,
§6.1, p. 128, especially conditions (1) and (2) and the nonarchimedean
complement. See also §2.5 (3), p. 37, and §2.6, p. 38. This module states
the result in rational coordinates.

Take a twisted source $M$ over a nonarchimedean local field of
characteristic zero with `AdmissibleCharacter M`. Write $G$ for the
group of rational points in its left chart. Fix a compact open $H$ of $G$.
The assertion gives one compact open $U$ for all complex linear forms $a$
on the space of distributions on $G$ meeting the following two tests.

* If a `TemperedOmega M` has zero $H$-fixed space, $a$ kills its trace.
  This applies also to reducible representations.
* `OnInductions` tests each rational twisted parabolic chart `Q` with
  admissible Levi character, each full lattice coordinate system for that
  Levi in universe zero and each `TemperedOmega` there whose underlying
  representation is irreducible. For every normalized action `P` in the
  common compact picture of `TwistedInduction`, form
  $$
  D(\nu)(f)=\operatorname{tr}\big(\rho_\nu(f) B_\nu\big),
  $$
  where $B_\nu$ is the value at the ambient origin, and integration uses
  `M.D.dg`. This is `inducingTrace`. Require $\nu\mapsto a(D(\nu))$ to
  lie in `phaseSpan`, the complex linear span of the height characters.

Then some compact smooth $U$-biinvariant test $f$ satisfies
$\operatorname{tr}(\tau(f))=a(\operatorname{tr}\tau)$ for every
`TemperedOmega M`. Equality is required on these characters. Neither the
values of $a$ outside their span nor the uniqueness of $f$ enters the
conclusion.

## Relation with the source

The formulation restricts attention to functionals obtained by applying
$a$ to actual trace distributions. Additivity and vanishing on a summand
whose twisted operator permutes the ordinary constituents without fixed
points correspond to additivity of the trace and vanishing of the diagonal
blocks. Scalar covariance follows from linearity in the origin operator.
Thus the distribution formulation imposes the relations in §6.1 before
testing polynomiality. Each prescribed Levi origin splits the affine
parameter of §2.6. The extra constant in the affine parameter acts by a
scalar. In the nonarchimedean case the height lattice is discrete, so a
compactly supported function on it gives exactly a finite linear combination
of phases. This accounts for `phaseSpan` after the splitting.

The common level in §6.1 is expressed here in ordinary left coordinates.
For a twisted biinvariance level $H'$ and twisting automorphism $\theta$,
ordinary biinvariance holds at $H'\cap\theta(H')$. This choice is independent
of the functional. Applying the source theorem in the rational formulation
requires realizing the parabolics, the twists and normalized inductions
in these charts. Existence of such realizations is part of the mathematical
work in establishing this statement.
