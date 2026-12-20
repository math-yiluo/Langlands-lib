# Restriction on the stable orbital quotient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35 and I.3.1 pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
pass from the identity of regular orbital integrals to the identity of
stable sums using the same rational representatives in both spaces.
The integral used here is the lifted version in [AuxiliaryLevi](AuxiliaryLevi.md)
of the normalized test integral of Waldspurger, *La formule des traces
locale tordue*, §5.4 p. 125 (`waldspurger-2012-formule-traces-locale-tordue`,
PDF SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).

## Two geometric and analytic inputs

Work over a nonarchimedean local field of characteristic zero. Use the
quasi-split, geometrically inner [auxiliary spaces](Auxiliary.md) and
compatible Levi inclusions of `AuxiliaryLevi`. Write $j_1$ for the
inclusion of twisted spaces upstairs. A common regular point $p$ is
strongly regular in the upstairs Levi and has strongly regular image
$j_1(p)$ upstairs in the ambient space.

* `StableClassRestrictionStatement` asks that every finite transversal
  of rational conjugacy in the stable class of $p$ map bijectively under
  $j_1$ onto such a transversal for $j_1(p)$. It includes ambient strong
  regularity of the images.
* `StableSeparationStatement` asks that a Levi test with all common
  regular stable sums zero have zero class in the [stable quotient](Stable.md).
  The sums must converge and measures must be coherent under rational
  conjugation and translation by the auxiliary central torus. In addition
  `Stable.CentralMeasures` requires the identity on the projected neutral
  centralizers to preserve their Haar measures for translates by the
  center of the full group of rational points of the upstairs Levi. This
  allows perturbation by small elements of the split center of the Levi
  without changing the relative weights of rational orbits in a stable sum.

## Conditional descent

`StableRestriction.evaluation` takes the chosen Levi representatives and
uses the first input to obtain ambient representatives. The covariance
identity at the identity of the central torus replaces the chosen ambient
sum by this sum. Reindexing the finite sum and applying the individual
orbital comparisons gives

$$
 S^{\widetilde M_1}(p,g) = S^{\widetilde G_1}(j_1(p),f).
$$

`StableRestriction.descent` applies this argument with $g$ the lifted
constant term of $f$. It assumes both inputs, convergence and coherence,
compatible characters and measures, stable covariance, the auxiliary test
and orbit statements and their torus, Jacobian and discriminant inputs.
If $f$ has zero stable class, the displayed formula annihilates all common
regular evaluations of $g$. Separation kills its class, so the linear
map on tests descends. On the quotient `eq_of_eval` applies separation
to the difference of two test representatives. This proves uniqueness
of the descended map with the stated evaluations and test formula.
