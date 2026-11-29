# The local pushforward of the Lie orbit map

The module `Langlands.Analysis.Local.LieChartLocal` proves the local change of variables for
the Lie orbit map `lieOrbitMap hcomm : (T g, y) ↦ g⁻¹ y g` of
`Langlands.Analysis.Local.LieChartMaps`, from `LeftQuotient T × C` to `R`, at every point
`(T g₀, y₀)` with `y₀` transversally regular. Here `T = torusGroup γ`, `C = centralizerAlg F γ`
is commutative, `γ` is in regular position, `F` is a complete, proper, ultrametric
nontrivially normed field, `R` a finite-dimensional, complete, ultrametric normed `F`-algebra,
and `R`, `Rˣ` and the coset space carry Borel structures. The constant in front of the
pushforward is one global constant times the Haar scaling factor of `transverseAd`.

## Auxiliary facts

- `restrict_image_eq_map_restrict`: if a measurable equivalence `e` fixes `μ`, then
  `μ.restrict (e '' s) = (μ.restrict s).map e`.
- `unitConj g`: conjugation `x ↦ g⁻¹ x g` as a homeomorphism of `R`.
- `isClosed_torusGroup`, `torusQuotient_t2Space`: `T` is closed in `Rˣ`, so the coset space is
  Hausdorff.
- `restrict_image_cosetChart_of_le`: on every closed ball of radius `ρ ≤ r` inside an
  admissible ball of radius `r` on which the product map is a bijection with the pushforward
  identity of `exists_productMap_pushforward`, a compatible quotient measure `ν` restricted to
  the coset image of the ball is `cosetConst hγ hr μ μT` times the pushforward of restricted
  additive Haar measure. This restricts `restrict_image_cosetChart` (radius `r`) to the smaller
  image, using injectivity of the coset chart (`cosetChart_injOn`).
- `cosetConst_ne_zero`, `cosetConst_ne_top`: the coset constant is positive and finite.
- `exists_eq_smul_addHaar`: every additive Haar measure on a locally compact second countable
  group is a positive finite multiple of a given one (`isAddLeftInvariant_eq_smul`).

## Coordinates near `(T g₀, y₀)`

- `lieCoord γ g₀ y₀ (v, s) = (T (1 + v)⁻¹ g₀, y₀ + s)`: the coset chart followed by right
  translation by `g₀`, and translation by `y₀` on the centralizer. `lieCoord_zero` locates the
  base point, `measurable_lieCoord` and `continuousOn_lieCoord` give regularity, and
  `image_lieCoord_closedBall` writes the image of a closed ball as a product.
- `continuousOn_lieChart`, `continuous_lieOrbitMap`: continuity of the chart on admissible
  balls and of the Lie orbit map (its composite with the open quotient map is continuous).
- `lieOrbitMap_lieCoord`: on the admissible ball,
  `lieOrbitMap (lieCoord γ g₀ y₀ x) = unitConj g₀ (lieChart γ y₀ x)`, by
  `lieOrbitMap_rightTranslate`.

## The pushforward

- `map_lieDerivative`: if `transverseAd hy₀` scales additive Haar measure on the transverse
  space by `c`, then `lieDerivative` maps `coordHaar γ` to `c • ringHaar hγ`, since
  `lieDerivative` is `coordCLE hγ ∘ (transverseAd × id)`.
- `restrict_image_lieCoord`: for a σ-finite `ν` compatible with right invariant Haar measures
  `μ` and `μT`, `ν.prod addHaar` restricted to `lieCoord '' closedBall 0 ρ` (`ρ ≤ r`) equals
  `cosetConst` times the pushforward of `coordHaar γ` restricted to the ball under `lieCoord`.
  The right translation by `g₀` preserves `ν` (right invariance in `IsCompatible`) and the
  translation by `y₀` preserves additive Haar measure.
- `map_restrict_image_lieCoord`: let `μR` be an additive Haar measure on `R` invariant under
  every `unitConj g`, with `ringHaar hγ = K₁ • μR`, and suppose the chart pushforward identity
  of `local_map_restrict_eq_of_hasStrictFDerivAt` holds for `lieChart γ y₀` on the ball of
  radius `ρ`. Then the Lie orbit map pushes `ν.prod addHaar`, restricted to
  `lieCoord '' closedBall 0 ρ`, to `(cosetConst * c * K₁) • μR` restricted to the image. By
  `lieOrbitMap_lieCoord` the pushforward is the image under `unitConj g₀` of the chart
  pushforward, which is `c • ringHaar` restricted to the chart image by `map_lieDerivative`;
  conjugation invariance of `μR` moves the restriction to the conjugated image.

## Existence

`exists_lieOrbitMap_localPushforward`: given a compatible quotient measure `ν`, an additive Haar
measure `μC` on `C` and a conjugation-invariant additive Haar measure `μR` on `R`, there is a
constant `K` with `0 < K < ∞` such that for every `g₀`, every transversally regular `y₀ ∈ C`
with `(addHaar).map (transverseAd y₀) = c • addHaar`, and every neighbourhood `N` of
`(T g₀, y₀)`, there is an open set `W ⊆ N` containing `(T g₀, y₀)` on which the Lie orbit map is
an open embedding and

`((ν.prod μC).restrict W).map lieOrbitMap = (K * c) • μR.restrict (lieOrbitMap '' W)`.

The constant `K` depends only on `γ`, `μ`, `μT`, `μC` and `μR`: one admissible radius `r` is
fixed first, and `K` is the product of the factor between `μC` and `addHaar`, `cosetConst` at
radius `r`, and the factor between `ringHaar hγ` and `μR`. For given `g₀`, `y₀`, take
`W = lieCoord '' closedBall 0 ρ` with `ρ ≤ r` below the radius of
`local_map_restrict_eq_of_hasStrictFDerivAt` for `lieChart γ y₀` (strict derivative
`hasStrictFDerivAt_lieChart`) and small enough that `lieCoord` maps the ball into `N`. `W` is
open as a product of a right translate of an open coset image (`isOpen_image_cosetChart`) and a
translate of an open ball. It is compact, and the Lie orbit map is injective on it by
`lieOrbitMap_lieCoord` and injectivity of the chart, hence a closed embedding of `W`; its range
is the conjugate by `g₀` of the image of a closed ball under the homeomorphism `lieDerivative`,
which is open.

## Origin

This is the local calculation behind Weyl's integration formula on the Lie algebra: near a
regular point of a Cartan subalgebra the map `(x, H) ↦ x.H` is a local homeomorphism whose
Jacobian, in compatible Haar normalizations, is the absolute value of the discriminant
`η(H) = det(ad H)_{g/h}` (Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups*, with notes by S. DeBacker and P. J. Sally, Jr., University Lecture Series 16,
AMS, 1999, §1.3, Lemma 1.8, printed p. 8). The factor `c` is the reciprocal of this Jacobian:
a linear automorphism `L` pushes additive Haar measure to `|det L|⁻¹` times itself, with `|·|`
the modulus of `F`, so `c = |det transverseAd y₀|⁻¹`, which is `|η(y₀)|⁻¹` when `C` is a Cartan
subalgebra (see `Langlands.Analysis.Local.LieChartMaps`). Thus `μR` near the image point is
`(K c)⁻¹` times the pushforward, and the weight `|η|` of Lemma 1.8 multiplies the source measure.
The proof here is an internal derivation in additive coordinates, parallel to
the group version `exists_orbitMap_localPushforward` of
`Langlands.Analysis.Local.WeylChartLocal`.
