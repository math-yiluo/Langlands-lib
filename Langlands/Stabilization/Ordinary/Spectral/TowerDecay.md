# Ordinary compact theta on logarithmic heights

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.7 (3), p. 951, define the Schwartz property by rapid
decrease of the coefficients on height slices. VIII.1.8 (1), p. 952,
proves this property for compact theta by the recursion of VIII.1.5 (1)
and the weighted character formula. This is the ordinary term in the
local comparison used by Arthur, *A stable trace formula III*, §4,
proof of Lemma 4.3(a), pp. 56–57.

## The smoothness input

For a `Twisted.CharacterTower` $Y$ over a finite partially ordered set
of Levi indices, `smoothWeightsAt Y l` requires that for every $g>l$,
common label $i$ at $l$ and compact test $f$ at $g$, the weighted
character of the $(l,g)$ model evaluated on $f$ is `TorusSmooth` in
its own imaginary twist coordinates. Thus the various upper groups
can use different bases. This hypothesis concerns smoothness alone.
No rational extension or assertion about poles is made here.

Suppose also that $Y$ represents the given `OrdinaryMaps`. Then for
the trace $T_i$ from the common family, the $y$-component of the
ordinary image $\phi_l^g(f)$ satisfies
$$
 T_i\big((\phi_l^g(f))_y\big)
   = \int \operatorname{phase}(-e(y),s) J_i(s,f)\,d\sigma(s)
$$
for $l<g$, using that model's height equivalence $e$ and probability
Haar measure $\sigma$. The right side is `heightCoefficient`.
`rapid_heightCoefficient` commutes the factors and applies the
[derivative estimate](HeightDerivative.md) for `torusCoefficient`.
A basis presenting a full lattice supplies an integral basis with
real linearly independent images. Thus `rapid_from_full_lattice`
transports the bounds to the original logarithmic height group by
[extension of linear forms](HeightForms.md).

## The recursion and endpoint identification

`schwartz_tower_phi` uses this calculation for strict inclusions.
On the diagonal the image is compact, with only finitely many nonzero
coefficients. Off the order relation it vanishes. The Schwartz
classes for the range of $i\mapsto T_i$ form a submodule, so
`schwartz_tower_theta` follows by [compact recursion](ThetaSchwartz.md).

For a `Twisted.MeasuredPair` with top and bottom indices, suppose the
bottom traces are `Aligned` with a family $\chi_i$ on the Levi source
$M$. This means the corresponding components agree after identifying
the two logarithmic height groups with a common subgroup by maps
$a$ at the bottom and $e$ on $M$. For the ordinary `theta` image
of an ambient class $f$, the coefficient at $x$ then equals the tower
coefficient of the compact theta image of the top class at
$a^{-1}(e(x))$. The integral basis supplied by the bottom spectral
frame has real independent images by `heightImage_real_independent`.
This proves `schwartz_measured_theta` on the original heights of $M$,
for the range of $\chi$. Identifying these traces with a desired
family of tempered characters is a separate hypothesis.
