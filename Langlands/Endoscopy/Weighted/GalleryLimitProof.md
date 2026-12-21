# The weighted limit from triangular equations and height galleries

`Unramified.galleryLimit` proves [GalleryLimitStatement](GalleryLimit.md).
The limit concerns the signed sum `A.deformation` on the given orbit chart.
The argument assumes the chart, the realization of its heights and the
parabolic and rank one data in `Galleries`.

## Denominators and corrected norms

Write $T=\operatorname{positions}(F,S)$ and $K=C.L.K$. For each $\omega$,
apply the second part of [`triangularWalls`](TriangularWallsProof.md),
which proves [TriangularOutputStatement](TriangularWalls.md), to the components
$w_\omega(b,x)_k$. Its common denominator and numerators of degree at most
$D$ in $x$ give `V.Denominators w`. The equality holds for all $x$ and $k$
simultaneously near one within $T$.

The compact set $K$ is measurable and has finite Haar measure. It has
positive measure by hypothesis. Fix the gallery supplied for $\omega$.
With $t_j(b)=\psi_j(b)$ and $X_j(b)=\|t_j(b)-t_j(b)^{-1}\|$, use the
character $t_{r(i)}$ and exponent $d_i$ at step $i$. Apply
[`galleryMass`](GalleryMassProof.md) to the reference motion, its
measure-preserving coordinate map and the given step motions with common
ambient orbit measure and points. The terminal identity uses the **raw**
norm $\|w_\omega(b,x)\|$. In [Realizes](ExtremalHeights.md), the same
unscaled vector agrees with the representation vector on the relevant
part of the chart. The resulting `PositiveMass` estimate on $K$
concerns this norm multiplied by

$$
\prod_i X_{r(i)}(b)^{d_i}
= \prod_j X_j(b)^{\sum_{i:r(i)=j}d_i}
= \prod_j X_j(b)^{\operatorname{order}(\omega,j)}
= \|V.\mathrm{factor}(\omega,b)\|.
$$

`prod_by_direction` regroups the factors by `Finset.prod_fiberwise` and
uses `Finset.prod_pow_eq_pow_sum` on each fiber. The exponent equality
comes from `Galleries`. Empty fibers contribute one, so this includes a
gallery of length zero. The last equality uses `norm_factor_eq` from
[ExtremalCoordinatesProof](ExtremalCoordinatesProof.md). By `norm_smul`
the estimate is exactly `V.Mass w` at $\omega$.

## Passage to the limit

Separation of constants gives density of $T$ by
[`dense_positions`](UnitSpecializationProof.md). Now
[`orbitMass`](PolynomialMassProof.md) uses this density, the denominators
and the mass estimates to obtain `V.Bounds w` for the corrected vectors.
Positive measure implies $K$ is nonempty. Apply
[`extremalLimit`](ExtremalHeightsProof.md) with these bounds, the original
`V.Realizes w` and the same denominators. This proves successive
integrability for every intermediate Levi weight on a common neighborhood
within $T$. The signed sum tends to its `limUnder` there. `CompactValue`
expresses this limit as the value at one of a finite complex linear
combination of compact integral terms involving logarithms of polynomial
norms. The combination agrees with the sum near one within $T$.

## Relation to the sources

The chart criterion addresses the limit in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5 (1) and
the lemma on pp. 194–196 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
Their proof compares two families by descent in (2). The argument here
uses the supplied gallery formulas and a positive measure estimate to
obtain the bounds needed for the polynomial coordinate method.

For the raw and corrected vectors, the ratios between chambers and the
compact integrals, compare Arthur, *The local behaviour of weighted orbital
integrals*, (3.2)–(3.3) and (3.8) on pp. 237–239, (4.1)–(4.3) on
pp. 240–241, Corollary 4.3 on p. 244 and (6.4)–(6.5) on pp. 252–254
(`arthur-1988-local-behaviour-weighted-orbital-integrals`, SHA-256
`f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`).
