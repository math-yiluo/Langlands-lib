# Same-Levi Jordan–Hölder factors of supercuspidal inductions

This module proves the internal
`LeviSupercuspidalSameLeviFactorsStatement` (module
`LeviSupercuspidalAssociationFactorsReduction`) from four representation-theoretic
statements. This is the case `M' = M`, `ρ' = ρ` of implication (i) ⇒ (iii) of Renard 2026,
VI.5.4 Theorem (printed pp.173–175 / PDF pp.179–181; source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).

Renard factors a Weyl element into elementary ones (Bernstein–Zelevinsky 1977, 2.17) and
treats an elementary element `w` by choosing a standard parabolic `T = S V` containing
both parabolics, with `w ∈ W_S` and `l(M) = 2` in `S` (printed p.175 / PDF p.181).
The Lean proof uses a gallery of dynamic parabolics of cocharacters of the split
component of `M`. At a wall, the dynamic centralizer `S` of the wall cocharacter
has at most two parabolic ranges with the given Levi embedding.

## Results

Both results assume, at carrier universe `v`:

- `hfilt`: VI.5.3 (iii), `LeviJacquetInductionSupercuspidalFiltrationStatement`;
- `hns`: VI.5.3 (ii), `LeviJacquetInductionNoSupercuspidalStatement`;
- `hhom`: the internal (i) ⇒ (ii), `LeviSupercuspidalAssociationHomStatement` (module
  `LeviSupercuspidalInductionAssociationReduction`);
- `hfl`: the internal finite-length statement,
  `LeviSupercuspidalInductionFiniteLengthStatement` (module
  `LeviSupercuspidalInductionFiniteLengthReduction`).

`haveSameJordanHolderFactors_of_isFacetStep` (**crossing a wall**). The setting is that of
`range_eq_or_range_eq_of_wall` (module `RepresentedParabolicFacetGeometry`):

- a maximal split torus `i : T → G` with finitely many relative roots;
- `f : A → T` and the split component `a : A → M` of `M`, with
  `groupHom f ≫ i = a ≫ e`, where `e : M → G` is a closed subgroup whose range is the
  torus centralizer of `a ≫ e`;
- regular `x`, `y` related by a facet step through `μ` for the restricted roots `F`.

Let `P_x = M N_x` and `P_y = M N_y` be actual parabolics with Levi embedding `e` and
ranges the dynamic parabolics `P(x)` and `P(y)`. Then for every irreducible `ρ` of `M(k)`
whose normalized Jacquet modules vanish along all proper actual parabolics of `M`, the
inductions `i_{P_x} ρ` and `i_{P_y} ρ` have the same Jordan–Hölder factors with
multiplicities.

`leviSupercuspidalSameLeviFactors_of_inputs hfilt hns hhom hfl :
LeviSupercuspidalSameLeviFactorsStatement`.

## Proof of the wall crossing

1. `exists_wallDatum` gives the actual parabolic `P_μ = S U_μ` with range `P(μ)` and
   `mS : M → S` with `mS ≫ lμ ≫ pμ = e`. `S` is connected reductive (a rational Levi).
2. `centralizer_rootCocharacter_eq` shows that the centralizers of the cocharacters of
   `x` and `y` are the range of `e`. `exists_wallParabolic` then gives actual parabolics
   `Q_x`, `Q_y` of `S` with Levi `M` (Levi maps composing to `mS`) and images `S ∩ P(x)`,
   `S ∩ P(y)`.
3. `range_eq_or_range_eq_of_wall` shows that every actual parabolic of `S` with Levi
   embedding `mS` has the range of `Q_x` or `Q_y`.
4. `P(x) ≤ P(μ)` and `P(y) ≤ P(μ)` by `parabolic_le_of_signs`: a member of `F` positive at
   `x` (or `y`) is nonnegative at `μ` (`IsFacetStep.nonneg_of_pos_left`/`_right`). Point
   images are compared through the published `pointImage_eq_range_carrier`.
5. `haveSameJordanHolderFactors_of_facet` (module `LeviSupercuspidalFacetFactors`) applies
   with these data.

## Proof of the same-Levi statement

Let `P = MN` and `P' = MN'` have the same Levi embedding `e = l ≫ p`, and let `ρ` be as
above.

1. The published `splitComponentStatement` gives the split component `a : A → M`. The
   published `parabolicRootPresentationExistence` gives a maximal split torus
   `i : T → G` and `f : A → T` with `groupHom f ≫ i = a ≫ l ≫ p`. Relative roots are
   finite (published `IsSplitTorus.finite_relativeRoots`). The torus centralizer of
   `a ≫ l ≫ p` is the range of `l ≫ p` (published `parabolicDynamic` and
   `IsRationalLeviSubgroup.exists_splitComponentCocharacter_of_dynamicParabolic`).
2. `exists_rootCocharacter_of_parabolic` presents `P = P(ν)` and `P' = P(ν')` with
   centralizers the range of `e`. Then `isRegular_of_centralizer_le` (module
   `RepresentedParabolicRootSigns`) shows `ν` and `ν'` regular.
3. Two parabolics with the same range and the same Levi embedding have isomorphic
   inductions (`leviInductionIsoOfRangeEq`, module `LeviInductionConjugation`). The
   finite-length statement gives a composition series, so these inductions have the same
   factors (published `FactorMatchingProof.haveSameJordanHolderFactors_of_equiv`).
4. The gallery lemma `reflTransGen_galleryStep` (module `RepresentedParabolicGallery`)
   joins `ν` to `ν'` by gallery steps. By induction along the chain, `i_P ρ` has the
   factors of `i_Q ρ` for every actual parabolic `Q` with Levi embedding `e` and range
   `P(y)`, `y` the current point. For a step from `x` to `y`, `x` is regular, so its
   centralizer is that of `ν` (`centralizer_eq_of_isRegular`), the range of `e`.
   `exists_parabolicDatum_of_centralizer_eq` then gives an actual parabolic `P_x` with
   range `P(x)` and Levi embedding `e`, to which the induction hypothesis applies.
   - Same-pattern step: `P(x) = P(y)` (`parabolic_eq_of_samePattern`), and step 3
     applies.
   - Facet step: `haveSameJordanHolderFactors_of_isFacetStep` applies.

   The published `haveSameJordanHolderFactors_trans` composes the two comparisons.
5. At `y = ν'` with `Q = P'` this is the claim.
