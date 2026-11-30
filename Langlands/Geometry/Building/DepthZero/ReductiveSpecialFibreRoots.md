# Reductive special fibres see every relative root

Module `Langlands.Geometry.Building.DepthZero.ReductiveSpecialFibreRoots`.

Let `D` be KP building data of a group `G` over a nonarchimedean local field `F` that satisfies
the group axioms, and let `x` be a facet of its building. This module proves the following. If
the special fibre `𝒢_x ⊗ 𝓀` of the neutral model at `x` is connected reductive, then every
relative root of `G` is the derivative of an affine root vanishing on `x`.

This is a necessary condition for reductivity of the special fibre, and its proof uses only
the axioms of `D` in the Library's formulation of KP Axiom 4.1.22(3), (6). For a non-reduced
root system it requires both `b` and `2b` to be derivatives of affine roots vanishing on `x`,
whenever both are relative roots. Compare Kaletha–Prasad, Theorem 9.9.3(1): the parahoric
model at `x` is reductive exactly when `x` is hyperspecial. This module proves only the
implication "reductive special fibre ⇒ every relative root is a derivative root at `x`".

## Declarations

- `Langlands.GroupScheme.roots_comp_iso_hom` (namespace `Langlands.GroupScheme`): for a torus
  `i : T → G` and an isomorphism `e : G ≅ G'`, `roots (i ≫ e.hom) = roots i`. One inclusion is
  `roots_subset_comp e.hom i`, the other `roots_subset_comp e.inv (i ≫ e.hom)` after cancelling
  `e.hom ≫ e.inv`.
- `SpecialFibreQuotientData.range_radicalInclusion_eq_bot` (namespace
  `Langlands.BruhatTits.IntegralModels`): if `Q` is a reductive-quotient datum of a relative
  component model `D` (`Q.IsReductiveQuotient`) and `D.neutral.specialFibre` is connected
  reductive, then the range of the specified radical inclusion `Q.radicalInclusion` is the
  trivial subgroup functor. The first clause of `IsReductiveQuotient` says that the radical
  inclusion is a unipotent radical (`IsUnipotentRadical`), and a connected reductive group has
  trivial unipotent radical (`IsConnectedReductive.hasTrivialUnipotentRadical`,
  `IsUnipotentRadical.range_eq_bot`).
- `SpecialFibreQuotientData.relativeRoots_quotient_eq_specialFibre`: under the same hypotheses,
  let `T : IntegralTorusData D S i` be an integral torus of `D` whose torus `T.torus` is split
  over the integral base `Spec R` (premise `IsSplitTorus T.torus.toGrp`). Then the relative
  roots of `T.specialFibreInclusion ≫ Q.projection` equal the relative roots of
  `T.specialFibreInclusion`. These are the roots of the special fibre `T.specialFibre` (the
  residue base change of `T.torus`) in the quotient `Ḡ_x` and in `𝒢_x ⊗ 𝓀`, respectively. The
  integral splitness is the premise of the quotient-root lemmas
  `Q.relativeRoots_subset_specialFibre` and `Q.mem_relativeRoots_iff_not_le_radical_lie` that
  the proof uses.
- `KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive`
  (namespace `Langlands.Geometry.Building`): let `D : KPBuildingDatum G` satisfy
  `D.SatisfiesGroupAxioms`, and let `x` be a facet of the building with
  `IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre`. For every
  presentation `x.val = D.base.translatedApartmentMap g '' Fa` with `Fa` a facet of the
  apartment, `relativeRoots D.base.i ⊆ facetDerivativeRoots D.base.toValuationBuildingData Fa`.
  So every relative root `b` of the maximal split torus is `ψ.linear = rootForm b` for some
  affine root `ψ` vanishing on `Fa`.

## Proofs

*`relativeRoots_quotient_eq_specialFibre`.* `Q.relativeRoots_subset_specialFibre` gives the
inclusion of the quotient roots in the special-fibre roots. For the converse,
`Q.mem_relativeRoots_iff_not_le_radical_lie` describes a quotient root as a nonzero character
whose weight space is not contained in the Lie algebra of the range of the radical. That range
is `⊥` by `range_radicalInclusion_eq_bot`, and the Lie algebra of `⊥` is the zero submodule. So
every nonzero character with a nonzero weight space in `Lie(𝒢_x ⊗ 𝓀)` qualifies.

*`relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive`.* Take `b` a relative root,
`Q = D.quotients.quotient x` and `T = D.models.torus (BuildingModelIndex.ofFacet x) g Fa hFc`,
the integral torus of the presentation.

1. The common-tori clause of the facet axioms (`common_tori`, KP Axiom 4.1.22(3)) for `x ≼ x`
   gives `T.IsClosedSplit`. So `T` is a closed split torus over the valuation ring, and its
   first component `hT : IsSplitTorus T.torus.toGrp` is the splitness over `Spec R`. The face
   relation `Fa ≼ Fa` is `AffineRootSystem.IsFacet.isFaceOf_self`. This integral splitness
   provides the lattice specialization `T.characterSpecialization hT` from the characters of
   the generic torus to those of `T.specialFibre`, and it passes to the special fibre, which is
   a residue base change. The proof gives `hT` to the derivative-root clause, to the character
   specialization and to `relativeRoots_quotient_eq_specialFibre`. The derivative-root clause
   (Axiom 4.1.22(6), `derivative_root_data`) gives a root datum `P` of
   `T.specialFibreInclusion ≫ Q.projection` with `Set.range P.root = roots`. Its root–coroot
   graph is the image of `facetDerivativeRoots Fa` under the specialization of characters and
   cocharacters.
2. The generic torus of `T` is `D.base.i ≫ (G.innerIso g).hom`, which has the same roots as
   `D.base.i` by `roots_comp_iso_hom`. Hence the specialization of `b` is a relative root of
   `T.specialFibreInclusion` (`IntegralTorusData.mem_relativeRoots_characterSpecialization_iff`).
3. By `relativeRoots_quotient_eq_specialFibre` it is a root of the quotient, hence `P.root j`
   for some `j`. The graph identity of step 1 writes `(P.root j, P.coroot j)` as the
   specialization of a pair `(a, a^∨)` with `a ∈ facetDerivativeRoots Fa`. Since
   specialization of characters is injective (`T.characterSpecialization` is an additive
   equivalence), `a = b`.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023, `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (PDF page = printed page
  + 31): Axiom 4.1.22(3), (6) (printed pp. 163–165, PDF 194–196); Theorem 9.9.3(1) (printed
  p. 380, PDF 411).

The statements here are derived. They combine the Library's formulation of Axiom 4.1.22 (the
fields `common_tori`, `derivative_root_data` and `reductive_quotients` of
`BuildingModelQuotientFamily.FacetAxiomClauses`) with the triviality of the unipotent radical
of a connected reductive group.
