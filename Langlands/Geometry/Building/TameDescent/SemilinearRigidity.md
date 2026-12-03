# Affine apartment factorizations and semilinear rigidity

Module `Langlands.Geometry.Building.TameDescent.SemilinearRigidity`.

Let `B(H)` be the reduced building of building data for `H` over `K` and `B(G)` that for
`G` over `L`. An `ApartmentMapFactorization` of `M : B(H) → B(G)` on a translated apartment
specifies a target chart and an affine map in those charts representing `M`.
`ApartmentMapFactorization.comp` composes the affine maps when the intermediate chart is
shared. This expresses the affine part of the apartment comparisons in KP Theorem 12.9.2.

Let `M₁, M₂ : B(H) → B(G)` satisfy `Mᵢ(g · y) = φ(g) · Mᵢ(y)` for one map
`φ : H(K) → G(L)`. Suppose that `M₂` is injective, that the range of `M₁` lies in the range
of `M₂`, and that each `Mᵢ` is affine from the base apartment `A(S)` of `B(H)` into one
apartment `gᵢ · A(S')` of `B(G)`.

`ValuationBuildingData.eq_of_semilinear_of_affine` proves `M₁ = M₂`. Its hypotheses are:

- every point of `B(H)` shares an apartment with every other point;
- the affine roots of `A(S)` form an affine root system (`IsAffineRootSystemWithRankZero`);
- `B(G)` has a metric realization for which every translated apartment chart is an isometry.

`KPBuildingAssignment.IsAvailableFor.eq_of_semilinear_of_affine` states the same result for
buildings of a KP building assignment for which Bruhat–Tits theory is available in the sense
of Definition 4.1.26 of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (Cambridge, 2023),
as corrected in the authors' *Corrections and additions* of 1 November 2024, p. 27.
The first two hypotheses come from the building axiom of the realization and from Axiom 4.1.6.
The metric comes from `KPBuildingAssignment.IsAvailableFor.rootMetricRealization`.

The result serves to compare the action of a Galois group on a building with the action of a
quotient Galois group on the fixed points of a normal subgroup, as in the proof of KP
Theorem 12.9.2 (printed p. 464). There, both maps in the comparison are semilinear for the same
Galois conjugation and have the same image. It is a derived result. KP state no such lemma, and
its proof uses the vertex and convexity arguments below.

## Proof

1. **Vertices** (`apply_apartmentMap_eq_of_isVertex`). Let `x` be a vertex of `A(S)`, and write
   `M₁(x) = M₂(y)`. For `g` in the sharp fixer `H(K)^♯_x`, `M₂(g · y) = φ(g) · M₁(x) =
   M₁(g · x) = M₁(x)`, so injectivity gives `g · y = y`. A vertex is the only point of the base
   apartment fixed by its sharp fixer (`KPApartmentData.eq_of_vertex_of_fixed_by_sharpFixer`).
   Common apartments extend this to all of `B(H)`
   (`ValuationBuildingData.eq_of_fixed_of_sharpFixer_le`), so `y = x`.
2. **Segments** (`apply_apartmentMap_lineMap_eq`). On `A(S)` both maps are charts composed with
   affine maps, and affine maps preserve `AffineMap.lineMap`. If the maps agree at the two
   endpoints, the two image segments in `B(G)` have common endpoints. The two segments are
   identified by `ValuationBuildingData.translatedApartmentMap_lineMap_eq`, which uses isometric
   charts and uniqueness of geodesics in the NPC metric.
3. **Convex hulls** (`apply_apartmentMap_vadd_eq_of_mem_convexHull`). Induction on a finite set,
   using `convexHull_insert` and step 2.
4. **Closed facets and the base apartment.** Each point `p` of `A(S)` lies in its closed facet.
   The closed facet is the convex hull of its finitely many vertices
   (`AffineRootSystem.convexHull_facetClosureVertexFinset`, after transport to the translation
   space with origin `p`). Steps 1 and 3 give `M₁ = M₂` on `A(S)`.
5. **All of `B(H)`.** Every point is `g · x` with `x ∈ A(S)`, and both maps are semilinear for
   `φ`.

The argument for closed facets follows `KPApartmentData.smul_apartmentMap_eq_of_mem_facetClosure`.
