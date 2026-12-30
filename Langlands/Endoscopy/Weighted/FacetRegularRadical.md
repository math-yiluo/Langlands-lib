# A regular element of a chart acts injectively on a dynamic radical

Module `Langlands.Endoscopy.Weighted.FacetRegularRadical`.

Let `C : Chart R P` be split coordinates for a connected reductive group `C.G` over a
nonarchimedean local field `F` with residue field `k`, `K` the separable closure of
`F`, and assume `WaldspurgerGood N (ringChar k)` with `Module.finrank ℤ D.X ≤ N`. A
rational Lie vector `x` is `C.RegularIn R x` when, after a geometric conjugation, it is
the toral vector `C.expand (X, 0)` of a toral point `X` that does not vanish on any root
of `R`.

This is the injectivity input of the change of variables `u ↦ Ad(u⁻¹) Z − Z` from the
unipotent radical to its Lie algebra (J.-L. Waldspurger, *Endoscopie et changement
de caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009),
§5.3, pp. 1790–1791). There `Z` is regular semisimple,
so `ad Z` has no kernel on the radical.

## Results

- `Chart.exists_maximalTorus_of_regularIn hp hr C hx`: if `C.RegularIn R x`, then the
  scheme centralizer `Lie.elementCentralizer C.G x` is represented by a maximal torus
  `j : T ⟶ C.G` over `F`.
- `radical_injective_of_maximalTorus hG ν hZ ht`: let `G` be connected reductive over a
  field, `ν` a cocharacter of `G`, `Z` a vector of the Lie algebra of the dynamic
  centralizer `Z_G(ν)`, and suppose the centralizer of `Z` is represented by a maximal
  torus. Then `⁅Z, x⁆ = 0` implies `x = 0` for every `x` in the image of the
  differential of `Dynamic.Affine.unipotentHom ν`, the Lie algebra of `U_G(ν)`.
- `Chart.RegularIn.smul`: `M.RegularIn T z` implies `M.RegularIn T (m • z)` for every
  rational point `m` of `M.G`.
- `Chart.radical_injective_of_regularIn hp hr C ν l hl z hz m`: let `l : L ⟶ C.G`
  represent the dynamic centralizer of `ν`, and let `z` be a Lie vector of `L` with
  `C.RegularIn R (l z)`. Then for every rational point `m` of `L`, the vector
  `Z = l(Ad(m⁻¹) z)` satisfies `⁅Z, x⁆ = 0 → x = 0` on the Lie algebra of `U_G(ν)`.

## Proofs

**Maximal torus.** Write `hx` as `Ad(g) x_K = C.expand (X, 0)` with `X` nonzero on the
roots of `R`. The chart field `C.toral X` gives a tangent vector `ξ` of the pinned split
torus with `C.expand (X, 0) = Ad(C.g) ξ`, so `Ad(C.g⁻¹ g) x_K` is the image of `ξ`
under the torus inclusion. The Weyl order is a unit in `K`
(`weyl_isUnit_of_good A C.L hp hr`). The root discriminant is a unit at the
coordinates of `X`: it is the product of the root linear forms, and through
`C.L.root` and `LeviCoordinates.coordinates_apply` each one evaluates to `X` at a root
of `R`. Then `GeometricLie.full_of_pinning` with
`GeometricLie.weylUnitCentralizer` says the torus represents the full centralizer of
that toral vector. `GeometricLie.toralConjugation` turns this into a maximal torus over
`F` representing the centralizer of `x`. The torus instances come from
`GaloisPinningData.isTorus_torus` and `SplittingAssembly.isAffine_of_isTorus`.

**Injectivity.** By `SubgroupFunctor.lie_eq_range` and
`Dynamic.Affine.isRepresentedBy_centralizerHom`, `Z` is the image of a vector `z` of
the Lie algebra of `Dynamic.Affine.centralizerScheme ν`. `range_centralizerHom` puts
`Z` in the weight-zero space of `ν`. `leviBracket` (for `ν` and its opposite) shows that
`ad Z` preserves `positiveWeights ν` and `negativeWeights ν`. To identify these
subspaces it uses `range_unipotentHom` and `weightSpace_opposite`. With the maximal
torus, the first part of `RadicalOpposition.centralizer_det` says that a vector
annihilated by `ad Z` has weight zero. By `disjoint_zero_sup`, the only weight-zero
vector in `positiveWeights ν` is `0`.

**Conjugation.** `Chart.RegularIn.smul` replaces the geometric conjugator `g` by
`g · m_K⁻¹` and uses `GeometricLie.extend_smul`. In the last theorem,
`smul_targetMapLieHom` rewrites `l(Ad(m⁻¹) z)` as `Ad(l(m⁻¹)) (l z)`, which is regular
by `Chart.RegularIn.smul`. The first two results then apply with `hG = C.redG`.
