# Rigidity of the building: proof that equivariant automorphisms are the identity

Module `Langlands.Geometry.Building.TameDescent.EquivariantRigidityProof`, namespace
`Langlands.Geometry.Building`.

## Content

`equivariantBuildingAutomorphism : EquivariantBuildingAutomorphismStatement.{u}` proves the
statement of the module `Langlands.Geometry.Building.TameDescent.GaloisAction`. Let `𝔅` be a
valid KP building assignment (`KPBuildingAssignment.IsValid`) and `G` a connected reductive group
over a nonarchimedean local field `F`. Let `Φ : B(G) ≃ B(G)` be an isomorphism of buildings
(`ValuationBuildingData.IsBuildingIso`) with `Φ(g · y) = g · Φ(y)` for all `g ∈ G(F)`. Then
`Φ` is the identity. No hypothesis is added to the statement.

### Mathematical origin

The statement extends Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge
University Press, 2023), Corollary 4.2.21 (printed p. 175, PDF p. 206). That corollary is about
equivariant isometries, and the statement here covers isomorphisms of buildings. The statement
Markdown `GaloisAction.md` (section "Rigidity") explains the extension. It also sketches a proof
by vertices, chambers and points of closed chambers, which follows the corrected proof of
Corollary 4.2.21 (KP corrections of 1 November 2024, PDF p. 29) and uses 4.1.12 (printed p. 161,
PDF p. 192).

The Lean proof takes a different route through the same axioms, described below. It uses only
these clauses of KP Definition 4.1.26 for the group `G`:

- Axiom 4.1.9 (printed p. 161, PDF p. 192, as corrected in the corrections, PDF p. 27): the
  field `bijOn_facetZeroStabilizer` of `ParahoricBuildingData.IsBuildingTitsSystem`, which says
  that the stabilizers `G(F)^0_F` of the facets `F` of `B(G)` are the admissible parabolic
  subgroups and that distinct facets have distinct stabilizers. Here only injectivity is used.
- Axiom 4.1.1 (printed p. 157, PDF p. 188): the stabilizer in `G(F)` of the apartment `A(S)` is
  `N(F)` (`HasNormalizerApartmentStabilizer`).
- The apartment axioms (`SatisfiesApartmentAxioms`), in particular that the affine roots of
  `A(S)` form an affine root system (KP Definition 1.3.1, with AR 4 as corrected in the
  corrections, PDF p. 2), in the Library's form `IsAffineRootSystemWithRankZero`.

## Proof

The proof has four steps, each a declaration of the module.

### 1. An affine map preserving every facet is the identity

`AffineRootSystem.apply_eq_self_of_forall_facetRel`: let `Ψ` be an affine root system
(`IsAffineRootSystemWithRankZero Ψ`) on a real affine space `A`, and let `h : A → A` be an
affine map with `facetRel Ψ x (h x)` for every `x`, that is, every `ψ ∈ Ψ` has the same sign at
`x` and at `h x`. Then `h x = x` for every `x`.

- Fix `ψ ∈ Ψ`. By the corrected AR 4 (`infinite_fiber`) there is `ψ₂ ∈ Ψ`, `ψ₂ ≠ ψ`, with the
  same derivative, so `ψ₂ = ψ + s` for a constant `s ≠ 0`.
- The affine functional `d = ψ ∘ h − ψ` vanishes on the hyperplane `{ψ = 0}` (there
  `ψ(h y) = 0` because `ψ` keeps its sign) and on the parallel hyperplane `{ψ = −s} = {ψ₂ = 0}`
  (there `ψ₂(h y) = 0`, so `ψ(h y) = −s`).
- An affine functional vanishing on two distinct level sets of a non-constant affine functional
  is zero (`AffineRootSystem.eq_zero_of_eq_zero_on_levels`; AR 1 gives `ψ̇ ≠ 0`). So
  `ψ ∘ h = ψ`, and therefore `ψ̇(h x − x) = 0`.
- The derivatives `ψ̇` span the dual space `V*` (AR 1, `span_derivativeRoots_eq_top`). So every
  linear form vanishes on `h x − x`, and `h x = x` (`Module.forall_dual_apply_eq_zero_iff`).

### 2. Every facet is mapped onto itself

`ParahoricBuildingData.image_eq_self_of_isEquivariantBuildingIso`: under Axiom 4.1.9 and the
apartment axioms, `Φ '' Y = Y` for every facet `Y` of `B(G)`.

- Equivariance gives `Φ '' (g · Y) = g · Φ '' Y`
  (`ValuationBuildingData.image_smul_of_equivariantEquiv`, module
  `Langlands.Geometry.Building.ValuationBuildingRealizationTransport`). Since `Φ` is injective,
  `g · Y = Y` if and only if `g · Φ(Y) = Φ(Y)`. So the facets `Y` and `Φ(Y)` (a facet because `Φ` is an isomorphism
  of buildings) have the same stabilizer in `G(F)^0`.
- Axiom 4.1.9 is stated for a chamber `C` of `A(S)`. A chamber exists because every facet of a
  locally finite reflection arrangement is a face of a chamber
  (`AffineRootSystem.IsFacet.exists_isChamber_isFaceOf`). The injectivity of
  `F ↦ G(F)^0_F` (from `bijOn_facetZeroStabilizer`) then gives `Φ(Y) = Y`.

This replaces the vertex and chamber steps of the sketch in `GaloisAction.md` and uses
equivariance only through stabilizers.

### 3. The apartment `A(S)` is fixed pointwise

`ParahoricBuildingData.apply_apartmentMap_eq_of_isEquivariantBuildingIso`: under Axioms 4.1.9
and 4.1.1 and the apartment axioms, `Φ(x) = x` for every point `x` of the image of `A(S)`.

- For `x ∈ A(S)` the facet of `B(G)` through `x` is the image of the facet of `x` in `A(S)`
  (`buildingFacetAt_translatedApartmentMap`). By step 2, `Φ(x)` lies in that facet, so
  `Φ(x) = x'` for a point `x'` of `A(S)` in the facet of `x`. Every point of `A(S)` is also some
  `Φ(y)` with `y` in its facet, so `Φ` maps the image of `A(S)` onto itself.
- The isomorphism of buildings is affine on `A(S)`: `Φ(x) = g₂ · f(x)` for some `g₂ ∈ G(F)` and
  an affine bijection `f` of `A(S)` (field `exists_affineEquiv` at `g₁ = 1`). Hence
  `g₂ · A(S) = Φ(A(S)) = A(S)`, and Axiom 4.1.1 gives `g₂ ∈ N(F)`.
- So `Φ(x) = h(x)` for the affine bijection `h = n ∘ f` of `A(S)`, where `n` is `g₂` acting by
  `normalizerAffineEquiv` (`normalizer_smul_apartmentMap`). Since the map `A(S) → B(G)` is
  injective, `h(x)` lies in the facet of `x`. Step 1 gives `h(x) = x`.

### 4. Conclusion

`equivariantBuildingAutomorphism`: every point of `B(G)` is `g · x` with `g ∈ G(F)` and `x` in
the image of `A(S)` (`exists_smul_apartmentMap`). Then `Φ(g · x) = g · Φ(x) = g · x` by
equivariance and step 3. The clauses used are read off the validity of the assignment:
`IsAvailableFor.titsSystem`, `affineRootSystem.apartmentAxioms` and
`existenceOfBuilding.building.normalizerApartmentStabilizer`.

## Remarks

- Steps 1–3 are stated for general parahoric building data with the named axioms as hypotheses,
  so they apply to any building data satisfying Axioms 4.1.1 (stabilizer clause) and 4.1.9 and
  the apartment axioms.
- The proof does not use the face relation or the vertices of `B(G)`, nor Lemma 4.2.20 of KP.
  If `B(G)` is a point (rank zero, `Ψ = ∅`), step 1 holds because the empty family of
  derivatives spans the zero dual space.
