# Properness of semisimple twisted orbits from the geometric inputs

This module derives `SemisimpleOrbitProperStatement` ([Source](Source.md);
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11(i)) from the two geometric statements of
[GeometricClass](GeometricClass.md):

- `GeometricClassClosedStatement`: for a twisted semisimple $p$, the set
  $O_p=$ `geometricClass θ p` of rational points of the geometric twisted
  class is closed in $G(F)$;
- `RationalClassOpenStatement`: for every $z$, the rational twisted class
  $R_z=\{x^{-1}z\,\theta(x):x\in G(F)\}$ equals $U_z\cap O_z$ for some open
  $U_z\subseteq G(F)$.

The theorem is
`semisimpleOrbitProper_of_geometricClass closed rational : SemisimpleOrbitProperStatement`.

## Geometric classes

`mem_geometricClass` unfolds the definition. `geometricClass_subset_of_mem`,
`mem_geometricClass_symm` and `geometricClass_eq_of_mem` show that $O_z=O_p$
for $z\in O_p$. This is pure group theory of twisted conjugation over
$\bar F$: if $\bar z=g^{-1}\bar p\,\theta(g)$, then twisted conjugation by $g'$
of $\bar z$ is twisted conjugation by $gg'$ of $\bar p$, and
$\bar p$ is obtained from $\bar z$ by $g^{-1}$.

## Closedness of the rational class

`rationalTwist_isTopological`: over a nonarchimedean local field, with the
topology of `PointInstances`, the twisted space `rationalTwist θ` is
topological. The automorphism of $G(F)$ induced by $\theta$ and its inverse are
continuous by `continuous_rationalPointMap`, so
`TwistedSpace.ofAut_isTopological` applies.

`isClosed_range_conj_of_geometricClass`: if $O_p$ is closed and every $R_z$ has
the form $U_z\cap O_z$ with $U_z$ open, then $R_p$ is closed. Indeed
$$R_p = O_p\cap\Bigl(\bigcup_{z\in O_p\setminus R_p} U_z\Bigr)^{c}.$$
$R_p\subseteq O_p$ is part of the hypothesis at $p$. If $y\in R_p$ lay in $U_z$
for some $z\in O_p\setminus R_p$, then $y\in U_z\cap O_z=R_z$, because $O_z=O_p$.
The two rational classes $R_p$ and $R_z$ would then meet, so $z\in R_p$, a
contradiction. Conversely, a point $y\in O_p\setminus R_p$ lies in
$U_y$, since $y\in R_y\subseteq U_y$. This is the argument that a rational
class is the complement in $O_p$ of the union of the other, relatively open,
rational classes (compare Platonov–Rapinchuk–Rapinchuk, *Algebraic Groups and
Number Theory*, vol. I, 2nd ed., §3.1).

## The reduction

Given $G$, $\theta$, $p$, a `SemisimpleModel` $m$ and $H=$ `neutralPoints m.i`,
the proof of `semisimpleOrbitProper_of_geometricClass` applies
`TwistedSpace.isProperMap_cosetOrbit_of_isClosed` from
[OrbitProperCriterion](OrbitProperCriterion.md) to `rationalTwist θ` with these
inputs:

- $G(F)$ is a locally compact, second countable, hence σ-compact, Hausdorff
  topological group (`PointInstances`);
- `rationalTwist θ` is topological (`rationalTwist_isTopological`);
- $H$ has finite index in the stabilizer $C$ of $p$. `schemeCentralizer`
  identifies the coset space of $H$ in $C$ with
  `IdentityComponent.RationalComponentQuotient m.Z`, which is finite by the
  instance `finite_rationalComponentQuotient`;
- $R_p$ is closed, by `isClosed_range_conj_of_geometricClass` applied to
  `closed` (using `m.semisimple`) and `rational`.
