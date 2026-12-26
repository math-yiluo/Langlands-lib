# Adjacent height ratios for a unipotent chart: the proof

`Langlands.Endoscopy.Weighted.Unramified.densityGallery` proves
[`DensityGalleryStatement`](DensityGallery.md). The theorem
`densityGallery_of` derives the statement from five published statements,
and `densityGallery` supplies their proofs:

| Statement | Proof used |
| --- | --- |
| [`TriangularOutputStatement`](TriangularWalls.md) | `triangularOutput` ([TriangularWallsProof](TriangularWallsProof.md)) |
| [`GalleryMassStatement`](GalleryMass.md) | `galleryMass` ([GalleryMassProof](GalleryMassProof.md)) |
| [`OrbitMassStatement`](PolynomialMass.md) | `orbitMass` ([PolynomialMassProof](PolynomialMassProof.md)) |
| [`DensityPositiveStatement`](DensityMass.md) | `densityPositive densityComparison` ([DensityMassProof](DensityMassProof.md)) |
| [`DensityPresentationStatement`](DensityPiece.md) | `densityPresentation` ([DensityPieceProof](DensityPieceProof.md)) |

The universes are instantiated as follows. The parameter set is the torus
`Torus F I`, in the universe of $F$. The reference marginal lives on
`LeftQuotient J × U.D.P.U`, where $J$ is a subgroup of $M$ and the radical
`U.D.P.U` is a subgroup of $G$. So `GalleryMassStatement` and
`DensityPositiveStatement` are used with the universe `max w u` for the
space carrying the measure. The proof adds no hypothesis to the statement
and constructs nothing beyond the products of functions described below.

Throughout, write $T=\operatorname{positions}(F,S)$ and
$\ell=\mathcal{N}_T(1)$ for the neighbourhood filter of one within
$T$. The chart `Q.chart D` of [DensityChart](DensityChart.md) has index
type `A.idx`, Haar measure `A.dz` and compact set `A.W` by definition. So
`V.Mass p` and `V.Bounds p` are statements about `A.dz` and `A.W`.

## Denominators

For each $\omega$, `triangularOutput` applied to the components
$p_\omega(b,x)_k$, with their hypothesis `TriangularOutput`, gives one
primitive denominator, a unit continuous at one with nonzero value there,
and numerators of degree at most $D$ in the chart variable. This is
`V.Denominators p` at $\omega$.

## Mass

Fix $\omega$ and take the data supplied by `Reference.Along`: measurable
functions $g_b$ on the reference marginal, a height gallery of length
$n$, motions $N_i$, directions $r_i$ and exponents $d_i$. Write
$\chi_i(b)=\psi_{r_i}(b)$ and
$$
  c(b)=\prod_{i<n}\|\chi_i(b)-\chi_i(b)^{-1}\|^{d_i}.
$$

1. Apply `galleryMass` to the reference motion $U$, the gallery, the
   motions $N_i$ with the characters $\chi_i$ and exponents $d_i$, the
   space of the marginal with the measure `U.D.marginal` itself and the
   identity map, which preserves it (`MeasurePreserving.id`). The region is
   the reference region $L$ of the `Reference`. It is measurable, of
   positive and finite measure by the fields of `Reference`. The terminal
   height condition is `HeightGallery.terminal` for the identity, as given
   in `Along`. The result is `PositiveMass` on $L$ along $\ell$ for
   $c(b)\,g_b$.

2. The private lemma `prod_by_direction` regroups a finite product by the
   fibres of $r$ (`Finset.prod_fiberwise`) and sums the exponents on each
   fibre (`Finset.prod_pow_eq_pow_sum`). With the exponent identity of
   `Along`, $\sum_{r_i=j}d_i=\operatorname{order}(\omega,j)$, and
   `norm_factor_eq` from [ExtremalCoordinatesProof](ExtremalCoordinatesProof.md),
   it gives
   $$
     \|V.\mathrm{factor}(\omega,b)\cdot p_\omega(b,x)\|
     = c(b)\,\|p_\omega(b,x)\|
   $$
   for all $b$ and $x$, using `norm_smul`. The lemma is the same as the
   private lemma of the same name in
   [GalleryLimitProof](GalleryLimitProof.md), which cannot be imported.

3. Apply `densityPositive densityComparison` to the `Reference`, the filter
   $\ell$, the functions $c(b)\,g_b$ on the marginal and
   $c(b)\,\|p_\omega(b,\cdot)\|$ on the chart. Both are measurable, as
   constant multiples of the measurable functions given by `Along`
   (`Measurable.const_mul`). They match eventually in the sense of
   `Reference.Matches`. Write $f$ for the coordinate map of the
   `Reference` and $q=(y,x,n)$ for its variable. Eventually $g_b$ matches
   the raw norm: for almost every $q$ with $f(q)\in L$ and every $z$ in
   `A.K`, $g_b(f(q))=\|p_\omega(b,A.e((x,z),n))\|$. Multiplying both sides
   by $c(b)$ gives the matching identity for the products. The
   positive mass of step 1 thus becomes `PositiveMass` on `A.W` for the
   Haar measure `A.dz` of $c(b)\,\|p_\omega(b,\cdot)\|$, which by step 2
   is `V.Mass p` at $\omega$.

## Bounds and the piece

`orbitMass` applied to the density of $T$, which is a hypothesis of the
statement, the chart `Q.chart D`, the denominators and the mass gives
`V.Bounds p`.

Finally let `W` be a `Presentation` of a moving orbit $P$ with stabilizer
$H$ and quotient measure $\sigma$ satisfying `W.Heights V p`.
`densityPresentation` applied to `W`, the root set and Levi space
hypotheses, the same extremal data `V` and vectors $p$, these heights,
the denominators and the bounds gives `P.Piece S σ`.

## Relation to the sources

The statement is part of the moving orbit calculation for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
with the unipotent measure and the adjacent parabolic ratios of Arthur,
*The local behaviour of weighted orbital integrals*, §§5–6, pp. 245–253
(`arthur-1988-local-behaviour-weighted-orbital-integrals`, SHA-256
`f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`).
The proof here is a formal assembly of the statements listed above. It
measures the gallery directly on the reference marginal and transfers the
resulting mass bound to the additive Haar chart through the density. It
does not follow a particular argument in either source.
