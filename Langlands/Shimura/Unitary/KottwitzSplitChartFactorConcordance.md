# The fundamental lemma on one factor of a split chart

Let `p` be a prime, `K` a CM field unramified at `p`, `w` a place of `K` above `p`, and `D` a
test datum for an unramified chart above `p`. `D` carries an unramified extension `L` of
`ℚ_p` with embedding `e_L : L → ℚ̄_p` and arithmetic Frobenius `φ`. When every place above `p`
splits, an element of the extension group of `D` is determined by its multiplier and its
components in `GL_n(K_w ⊗[ℚ_p] L)` at the upper places `w` (`upperFactor` and
`ext_of_upperFactor`, `Langlands/Shimura/Unitary/KottwitzSplitChartNormFibre.lean`). The
twist acts on such a component by `1 ⊗ φ` (`upperFactor_twist`, `factorFrobenius`). This module applies the fundamental
lemma for unramified base change of `GL_{r+1}` to one such factor. The fundamental lemma is
`fundamentalLemma`, the statement of Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle* (2011), §I.6.6, Théorème (printed p. 47).

The factor `K_w ⊗ L` is not a field in general, so the module identifies it with a product
of copies of one unramified field. Given a `ℚ_p`-embedding `e : K_w → ℚ̄_p`, the map
`k ⊗ l ↦ e(k) · e_L(l)` sends `K_w ⊗ L` onto the compositum `L'_w = e(K_w) · e_L(L)` in
`ℚ̄_p`. The twisted coordinates `x ↦ (ι(σ^i x))_i` of `CyclicAlgebraFieldCoordinates`
identify `K_w ⊗ L` with `L'_w^{m+1}`. The spherical reduction `cyclicProductSphericalReduction`
then transports the fundamental lemma for `L'_w / K_w` to the factor.

## Unramified fields

- `norm_padicAlgHom_eq`: a `ℚ_p`-embedding of a `p`-adic field `S` into `ℚ̄_p` computes the
  canonical (spectral) norm of `S`. The norm on `ℚ̄_p` is the spectral norm, and the minimal
  polynomial over `ℚ_p` is preserved by the embedding.
- `FiniteArtinSystemExistence.ramificationIndex_eq_canonical` identifies the ramification
  index for the supplied topological data with that for the canonical data.
- `rational_canonical_ramificationIndex`: `ℚ_p` is unramified (`e · f = 1`).
- `padicImageIntermediateField S e`: the image of `S` in `ℚ̄_p`, as a finite intermediate
  field.
- `inertia_fixes_image_of_unramified`: if `S` is unramified, the absolute inertia group of
  `ℚ_p` fixes `e(S)` pointwise. The image is isomorphic to `S` over `ℚ_p`, so it has the
  same ramification index (`PadicField.CanonicalTransport.ord_map`). The Library criteria
  `PadicField.absoluteInertia_le_fixingSubgroup_iff` and
  `PadicField.absoluteInertia_le_extensionGaloisMap_range_iff_ramificationIndex_eq` then turn
  `e = 1` into the inertia statement.
- `ramificationIndex_eq_one_of_inertia_le`: conversely, a finite intermediate field of
  `ℚ̄_p / ℚ_p` fixed pointwise by the absolute inertia group is unramified.

The module `KottwitzGeometricDescent` contains the same arguments as private lemmas for the
place embeddings of a geometric chart. This module restates them publicly, without a chart.

## The completion `K_w` as a `p`-adic field

- `splitPlaceField w`: `K_w` as a finite extension of `ℚ_p`, through the chart's base field
  `BaseField p ≅ ℚ_p` and the completion map.
- `splitGeometricBaseAlgebra`: `ℚ̄_p` as an algebra over `BaseField p` through
  `baseEmbedding` (a reducible definition, used as a local instance).
- `splitPlaceAlgHom w e`: a homomorphism `e : K_w → ℚ̄_p` over `BaseField p`, as a
  `ℚ_p`-algebra homomorphism out of `splitPlaceField w`.
- `splitPlaceField_ramificationIndex`: if `K` is unramified at `p`, and `e` detects the
  integers (`e x` is integral in `ℚ̄_p` exactly when `x` is integral in `K_w`), then
  `splitPlaceField w` is unramified over `ℚ_p`. By `norm_padicAlgHom_eq`, the canonical
  valuation of `K_w` and its adic valuation have the same valuation ring, so they are
  equivalent. The discrete valuation of the canonical data is therefore the adic valuation,
  and the adic valuation of `p` is that of a uniformizer because `w` is unramified over `p`.

## The factor field

Fix a test datum `D`, a place `w` above `p` and `e : K_w → ℚ̄_p` over `BaseField p`. Write
`L` for the field of `D.extension`.

- `factorTensorEmbedding D w e : K_w ⊗[ℚ_p] L → ℚ̄_p`, `k ⊗ l ↦ e(k) · e_L(l)`.
- `factorCompositum D w e`: the compositum of `e(K_w)` and `e_L(L)` in `ℚ̄_p`, an intermediate
  field of `ℚ̄_p / ℚ_p`, finite-dimensional (`finiteDimensional_factorCompositum`).
- `factorField D w e`: the compositum as a `p`-adic field (`PadicField.ofField`), and
  `factorFieldVal` its inclusion into `ℚ̄_p`.
- `factorFieldAlgebra`: `splitPlaceField w` acts on the factor field through `e`.
  `factorField_isScalarTower` gives the scalar tower over `ℚ_p`.
- `factorAlgebra`: `K_w ⊗ L` as an algebra over `splitPlaceField w`, by the left factor.
  `factorFrobeniusOver D w` is `factorFrobenius D w = 1 ⊗ φ` over `splitPlaceField w`. It
  makes `K_w ⊗ L` cyclic of degree `[L : ℚ_p] = localDegree p θ nfun * j`
  (`isCyclicAlgebra_factorFrobeniusOver`, from `isCyclicAlgebra_factorFrobenius`).
- `factorProjection D w e : K_w ⊗ L →ₐ[K_w] L'_w` is `factorTensorEmbedding`, with values in
  the compositum (`factorTensorEmbedding_mem`).
- `factorProjection_surjective`. Since `e(K_w)` is finite-dimensional, the compositum is the
  `ℚ_p`-subalgebra generated by `e(K_w)` and `e_L(L)`
  (`IntermediateField.sup_toSubalgebra_of_left`). The image of `factorTensorEmbedding` is a
  `ℚ_p`-subalgebra containing `e(k) = (k ⊗ 1)` and `e_L(l) = (1 ⊗ l)`, so it contains the
  compositum.
- `factorField_ramificationIndex`: if `K` is unramified at `p` and `e` detects the integers,
  then `L'_w` is unramified over `ℚ_p`. The absolute inertia group of `ℚ_p` fixes `e(K_w)`
  (`splitPlaceField_ramificationIndex`) and `e_L(L)` (`D.extension.unramified`), so it fixes
  their compositum (`IntermediateField.fixingSubgroup_sup`). Then
  `ramificationIndex_eq_one_of_inertia_le` applies, and the result is transported to
  `factorField` by the identity isomorphism.

## Topology and the concordance

The fields `splitPlaceField w` and `factorField D w e` carry their canonical topologies. The
algebra `K_w ⊗ L` carries the module topology over `splitPlaceField w` (`factorTopology`).
It is then a topological ring (`factor_isTopologicalRing`), since it is finite over
`splitPlaceField w` (`factor_moduleFinite`).

`exists_factorCoordinates_concordance`: assume `K` is unramified at `p` and `e` detects the
integers. Then there are `m`, `d`, an isomorphism `c : K_w ⊗ L ≃ₐ[K_w] L'_w^{m+1}` and an
automorphism `τ` of `L'_w` over `K_w` such that:

- `(m + 1) d = [L : ℚ_p]` and `L'_w / K_w` is cyclic of degree `d` with generator `τ`;
- `c x i = ι(σ^i x)`, where `ι = factorProjection D w e` and `σ = factorFrobeniusOver D w`;
- `σ` shifts the coordinates, and at the wrap `c (σ x) m = τ (c x 0)`;
- `c` and `c⁻¹` are continuous, and for every `r`, every unramified base change homomorphism
  `b` of degree `d` from the spherical Hecke algebra of `GL_{r+1}(L'_w)` to that of
  `GL_{r+1}(K_w)` (`IsUnramifiedBaseChangeHom`), and every tuple `ψ_0, …, ψ_m` of spherical
  functions on `GL_{r+1}(L'_w)`, the function `g ↦ ∏ ψ_i(κ(g)_i)` on `GL_{r+1}(K_w ⊗ L)`
  and `b(ψ_0 ⋯ ψ_m)` on `GL_{r+1}(K_w)` are concordant (`AreConcordant`) for `σ` and
  `[L : ℚ_p]`. Here `κ = cyclicProductGLCoordinates c` is the entrywise coordinate map. The
  measure on `GL_{r+1}(K_w)` is the normalized spherical Haar measure, and the measure on
  `GL_{r+1}(K_w ⊗ L)` is the image under `κ⁻¹` of the product of the normalized spherical
  Haar measures.

*Proof.* `exists_cyclicCoordinates` applied to `ι` gives `m`, `d`, `c` and `τ`, with the
coordinate formula, the shift and the wrap. Both `K_w ⊗ L` and `L'_w^{m+1}` have the module
topology over `splitPlaceField w`: the first by definition, the second by
`PadicField.padicTowerModuleTopology` and `IsModuleTopology.instPi`. So `c` and `c⁻¹`, which
are linear, are continuous (`IsModuleTopology.continuous_of_linearMap`). Both `K_w` and
`L'_w` are unramified over `ℚ_p`, so they have the same ramification index.
`cyclicProductSphericalReduction`, applied to `fundamentalLemma`, gives the concordance
with the degree `(m + 1) d = [L : ℚ_p]`.

The tensor-product presentation `K_w ⊗ L ≅ ∏ L'_w` is the cyclic product presentation of
Henniart–Lemaire §I.2.1 (printed pp. 10–11), for the extension `K_w ⊗ L` of `K_w`.
