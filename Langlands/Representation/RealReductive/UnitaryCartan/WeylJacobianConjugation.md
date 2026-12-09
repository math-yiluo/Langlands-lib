# The Weyl Jacobian under stable conjugation

Module `Langlands.Representation.RealReductive.UnitaryCartan.WeylJacobianConjugation`.

Let `G = productUnitaryGroup ι n p` (with `ι` finite) be the unitary group of the signature
adjoint `σ` on `A = ProductMatrices ι n = ι → M_n(ℂ)`, with Lie algebra
`𝔤 = unitaryLie ι n p = {X | σ X = -X}` (module `UnitaryCartan.LieStructure`). For `γ ∈ G` let
`𝔤_γ = unitaryCentralizerLie ι n p γ` be the Lie algebra of its centralizer. For `u` in the
centralizer of `γ`, let `D_γ(u)` be the Library's `weylDenominator 𝔤_γ u` (module
`Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward`): the real transverse
determinant of the map induced by `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_γ`. This is defined for every `γ`.
Its geometric meaning is the Weyl Jacobian: when `γ` is regular, its centralizer `H` is
commutative, the conjugation map `(Hx, u) ↦ x⁻¹ u x` on `H\G × H` is well defined, and
`|D_γ(u)|` is its Jacobian factor for compatible measures. For non-commutative centralizers the
conjugation map is not well defined on cosets (for `γ = 1` in `U(2)` the identity and the swap
matrix represent the same coset but conjugate `diag(1, -1)` to different points), and only the
algebraic determinant is meant.

Two points `γ, δ ∈ G` are stably conjugate when `δ = a γ a⁻¹` for a unit `a` of `A`, that is an
element of `∏_i GL_n(ℂ)`. Conjugation by such an `a` need not preserve `G` or `𝔤`, so it does not
directly compare `D_γ` with `D_δ`. The main theorem of this module shows that it preserves
`|D|`, with no regularity hypothesis. For regular points this is the fact that the Weyl integration formula has the same
Jacobian `|D|` on all Cartan subgroups in a stable class (compare Wallach, *Real Reductive
Groups I* (1988), §2.4.4, for the differential of the conjugation map in the Weyl integration
formula, and Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real
groups* (1983), §2.4, for stable conjugacy).

## Main results

- `abs_weylDenominator_conj`: let `γ, u, δ, v ∈ G` with `u` in the centralizer of `γ` and `v` in
  the centralizer of `δ`, and let `a ∈ Aˣ` with `δ = a γ a⁻¹` and `v = a u a⁻¹`. Then
  `|weylDenominator 𝔤_δ v| = |weylDenominator 𝔤_γ u|`.

Intermediate results:

- `det_mapQ_eq_det_add_proj`: if `S` preserves a subspace `W` of a finite-dimensional real space
  `V` and `q` is a projection of `V` onto `W`, the map induced by `S` on `V / W` has determinant
  `det(S (1 - q) + q)`. `exists_projection_onto`: every subspace has such a projection.
- `unitConj a`, `unitConjEquiv a`: conjugation `X ↦ a X a⁻¹` on `A` by a unit, as a real-linear
  map and automorphism. `commutantSubmodule γ`: the commutant `K_γ = {X | X γ = γ X}` of `γ` in
  `A`, as a real subspace. `unitTransverseMap v`: the map `X ↦ X - v⁻¹ X v` on `A`.
- `productUnitaryInvolution_complex_smul`: `σ(c X) = conj(c) σ(X)` for `c ∈ ℂ`.
- `realSplit`, `realSplitEquiv`: the real-linear isomorphism `𝔤 × 𝔤 ≃ A`, `(X, Y) ↦ X + iY`
  (`realSplit_bijective`).
- `realSplit_mem_commutant_iff`: for `γ ∈ G`, `X + iY ∈ K_γ` if and only if `X, Y ∈ 𝔤_γ`; that
  is, `K_γ = 𝔤_γ ⊕ i𝔤_γ`.
- `le_comap_unitTransverseMap`, `le_comap_transverse`: `X ↦ X - u⁻¹ X u` preserves `K_γ`, and
  `1 - Ad(u⁻¹)` preserves `𝔤_γ`, when `u` commutes with `γ`.
- `realSplit_transverse`: under `𝔤 × 𝔤 ≃ A`, `(1 - Ad(u⁻¹)) × (1 - Ad(u⁻¹))` corresponds to
  `X ↦ X - u⁻¹ X u`.
- `det_mapQ_transverse_sq`: for `u` in the centralizer of `γ ∈ G`, the square of the determinant
  of `1 - Ad(u⁻¹)` on `𝔤 / 𝔤_γ` equals the determinant of `X ↦ X - u⁻¹ X u` on `A / K_γ`.
- `det_mapQ_unitTransverse_conj`: for `γ, δ ∈ A` and units `u, v, a` with `u` commuting with
  `γ`, `v` with `δ`, `δ = a γ a⁻¹` and `v = a u a⁻¹`, the maps `X ↦ X - v⁻¹ X v` on `A / K_δ`
  and `X ↦ X - u⁻¹ X u` on `A / K_γ` have the same determinant.

## Proof

All determinants on quotients are computed through projections by `det_mapQ_eq_det_add_proj`,
which is the Library lemma `det_sliceMap` (module `LinearLieGroup.ConjugationJacobian`) with
`a = 1 - q`.

For `det_mapQ_transverse_sq`, choose a projection `q` of `𝔤` onto `𝔤_γ` and put
`M = T (1 - q) + q` with `T = 1 - Ad(u⁻¹)`, so that `D_γ(u) = det M`. Transport `q × q` through
`e = realSplitEquiv` to `P = e (q × q) e⁻¹`; by `realSplit_mem_commutant_iff`, `P` is a projection
of `A` onto `K_γ`. By `realSplit_transverse`, `S (1 - P) + P = e (M × M) e⁻¹` for
`S = unitTransverseMap u`, so its determinant is `det(M × M) = (det M)²` (`LinearMap.det_conj`,
`LinearMap.det_prodMap`).

For `det_mapQ_unitTransverse_conj`, let `c = unitConjEquiv a`. Conjugation by `a` carries `K_γ`
onto `K_δ` and satisfies `S_v ∘ c = c ∘ S_u`, where `S_w X = X - w⁻¹ X w`, since
`v⁻¹ = a u⁻¹ a⁻¹`. If `P` projects onto `K_γ`, then `P' = c P c⁻¹` projects onto `K_δ` and
`S_v (1 - P') + P' = c (S_u (1 - P) + P) c⁻¹`, which has the same determinant.

For `abs_weylDenominator_conj`, unfold `weylDenominator` with `transverseDet_eq`; by
`det_mapQ_transverse_sq` the squares `D_δ(v)²` and `D_γ(u)²` are the determinants on `A / K_δ`
and `A / K_γ`, which agree by `det_mapQ_unitTransverse_conj` (with `δ = a γ a⁻¹` read in `A`). Equal
squares give equal absolute values (`sq_eq_sq_iff_abs_eq_abs`).
