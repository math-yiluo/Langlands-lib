# Convergence of the auxiliary orbital integrals

This module proves `StableConvergenceStatement` ([Stable](Stable.md)):

```
theorem Langlands.Endoscopy.SimultaneousTransfer.stableConvergence :
    StableConvergenceStatement.{u}
```

The statement is an implication. Assume
[`SemisimpleOrbitProperStatement`](Source.md) and
[`OrbitIntegrableStatement`](OrbitRestriction.md). Let $F$ be a
nonarchimedean local field of characteristic zero, $E$ an
[`Auxiliary θ φ`](Auxiliary.md) datum with central extension
$C\to J\xrightarrow{\pi}H$, $H$ affine over $F$, and $S$ a `Stable E`
datum. Then `S.Converges` holds: for every regular lift $p\in J(F)$ and
every test $f$ in `E.testSpace S.χ`, the restriction
`E.restriction S.χ S.action p (S.projection p) f` is integrable for the
chosen quotient measure `(S.measures p).ν` on
$H_\delta(F)\backslash H(F)$. Here $\delta=\pi(p)$ and $H_\delta$ is the
neutral centralizer of the projected model `S.projection p`. In the
notation of [Stable](Stable.md), this is the absolute convergence of
$$
 \int_{H_\delta(F)\backslash H(F)}f(p^x)\,d\dot x ,
$$
the integral defining $I^{\tilde G'}(\delta_1,f_1)$ in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, p. 34,
without the discriminant factor.
Here $p^x$ is `S.action.act x p`, the conjugate of $p$ by any lift of
$x\in H(F)$ to $J(F)$.

The proof is the argument described in [Stable](Stable.md): the map
recording the projected orbit is proper, nonzero values of the
restriction lie over the compact support bound of the test, and the
integrand pulled back to $H(F)$ is continuous.

## Geometric outer order one

`GeometricallyInner.finiteGeometricOuterOrder` says that a geometrically
inner automorphism $\theta$ satisfies `FiniteGeometricOuterOrder θ` with
exponent $n=1$. If the base change of $\theta$ to the algebraic closure is
$\operatorname{inn}(t)$, then the first iterate of
$e\mapsto e\circ\theta_{\bar F}$ on the identity is
$\theta_{\bar F}=\operatorname{inn}(t)$ (`Function.iterate_one`,
`Iso.refl_trans`).

## The orbit lemmas

The following lemmas concern an `Auxiliary θ φ` datum $E$, an action
$A$ (`E.Action`), a regular point $p$ of $J$ and a projected model $P$
(`E.Projection p`).

- `Auxiliary.project_orbit`: for every coset $q$ of
  $H_\delta(F)\backslash H(F)$, the projection of the upstairs orbit point
  `E.orbit A p P q` is `cosetOrbit (rationalTwist θ) δ P.le q`, the
  $\theta$-twisted conjugate of $\delta$. On a representative $x$ this is
  the field `A.projects`: $\pi(p^x)=\delta^x$.
- `Auxiliary.continuous_restriction`: the function
  $x\mapsto f(p^x)$ on $H(F)$, the restriction composed with the quotient
  map, is continuous. A test is locally constant, hence continuous on
  $J(F)$ (`IsLocallyConstant.continuous`), and $x\mapsto p^x$ is continuous
  by the field `A.continuous`.
- `Auxiliary.restriction_support`: there is a compact $K\subset H(F)$ such
  that every coset $q$ with nonzero restriction is mapped into $K$ by
  `cosetOrbit (rationalTwist θ) δ P.le`. Take for $K$ the support bound
  in the definition of `E.testSpace χ`: if $f(p')\ne0$ then
  $\pi(p')\in K$. Apply this to $p'$ = `E.orbit A p P q` and use
  `project_orbit`.

The test need not have compact support on $J(F)$. Only its projected
support bound is used.

## The theorem

Fix $p$ and $f$, and write $P$ for `S.projection p`.

1. Properness. `SemisimpleOrbitProperStatement` applies to $H$, the
   automorphism $\theta$, the point $\delta=\pi(p)$, the semisimple model
   underlying $P$ and the inclusion `P.le` of the neutral centralizer in the
   twisted centralizer. Its hypotheses are met: $H$ is affine with affine
   structure morphism and locally of finite type, and $F$ has
   characteristic zero (hypotheses of the statement). $H$ is connected
   reductive by the field `downstairs` of $E$ (`IsQuasiSplit` contains
   `IsConnectedReductive`). $\theta$ has finite geometric outer order by
   the field `innerDown` and the lemma above. Hence
   `cosetOrbit (rationalTwist θ) δ P.le` is a proper map
   $H_\delta(F)\backslash H(F)\to H(F)$.
2. Integrability. `OrbitIntegrableStatement` applies to the group
   $H(F)$ with the topology and Borel structure of `PointInstances`,
   which is a Hausdorff, locally compact, second countable topological
   group. It is used with the subgroup $H_\delta(F)$, the Haar measure
   `S.dg`, the orbit measure `S.measures p` and the proper map of step 1
   into $X=H(F)$. Its function hypotheses are `continuous_restriction` and
   `restriction_support`. It gives integrability of the restriction for
   `(S.measures p).ν`.

The proof uses neither the central character property of the tests nor the
openness, surjectivity or kernel fields of the action.
