# Vanishing of the regular auxiliary sum for a fixed local family

`RegularVanishingStatement` combines the coefficient calculation and the
recollement argument for (3) of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.6.10, pp. 722–728 and 741–744.
The result is conditional on the geometric and transfer inputs below.

## Summand

Fix the endoscopic Levi datum $F$ (the datum denoted $M'$ in the source),
with nonzero `barredCentreOrder`, a finite set $V$ of places and a common
finite-dimensional real inner product space for the split components.
Choose an origin for the coset of parameters in (3). The group `d.B`
models the resulting parameter group, where $d$ is a `CentreAssociation`
for a `ComponentDiagram` $c$. Its translation subgroup
$\mathcal Z=\mathrm{range}(d.\mathrm{translation})$ and the product of
local parameter groups $\prod_v Q_v$ are finite.

The function `data` assigns `none` to excluded parameters and a
`RegularContribution` to included ones. This models the ellipticity
restriction on the local family in (3). Each contribution $r$ specifies
an ambient endoscopic datum, split components `s`, a centre diagram `k`,
fixed centres `T` for the common upper families and a relative centre map
`dual`. It includes the hypotheses of `RegularCoefficientStatement` on
ellipticity, the centres at the intersection family, and the surjectivity
and commutation properties when the real map is invertible. The predicate
`Regular` here means invertibility of this real map $D$ on p. 723.

The weight is zero on `none` and otherwise the complex image of
`r.s.coefficient r.k r.T`, the expression in (4) using the global Levi
coefficient and a sum of products of stable descent factors. With local
orbital values $O_v(x)$, assume finite support of
$$
 t(x)=\mathrm{weight}(\mathrm{data}(x))\prod_{v\in V} O_v(x).
$$

## Inputs on the invertible locus

For each included $x$ with invertible real map and nonzero orbital product
assume the following.

* `ProjectsTo` gives a commutative square from the relative centre map
  `dual` to the pair of projections of $c$, surjective on the target side.
  The global and local component indices of `ComponentLiftStatement` are
  finite and the local connected groups admit roots of all positive orders.
* Every $zx$, for $z\in\mathcal Z$, is included. `Corresponds` identifies
  the five real subspaces or families defining $D$, and gives bijections of
  the respective kernels of `dual` and the two local maps at each place.
  These are the identifications needed to compare the factors of (6)
  under (15).
* A `RecollementOrbit` gives the test changes and a distribution supported
  at the specified stable class in the sense of annihilation on tests
  vanishing on stable neighborhoods. A linear functional on a subspace
  containing all the transported distributions gives $\prod_v O_v(zx)$
  on the transport indexed by $z$, as on p. 728.
* `CharacterFormula` supplies one of the two calculations on pp. 741–744
  for the multipliers of those test changes. In the constant case, the
  value on a compatible pair is the character of its family, and some
  adjustable family lies outside the kernel. In the norm case all families
  are adjustable and the multiplier is the product of the local characters
  of a stable norm class, locally constant at the distinguished point.
  The finite abelian norm quotients have surjective local dual maps and one
  norm coordinate at that point is nonidentity. The local adjustments and
  the group of compatible pairs are as in `RecollementSum`.

The conclusion is $\sum_{z\in\mathcal Z} t(zx)=0$ for every $x$, and
$\sum_x t(x)=0$. In the notation of (3) this is vanishing for one fixed
family $\widehat L_V$. The statement does not construct the endoscopic
realization of these inputs, deduce the character calculations from
transfer factors, or perform the preceding induction and regrouping of (1).
