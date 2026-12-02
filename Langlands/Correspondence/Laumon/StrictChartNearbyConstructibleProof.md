# Bounded constructibility of the nearby cycles of strict charts: proof

The module `Langlands.Correspondence.Laumon.StrictChartNearbyConstructibleProof` proves
`StrictChartNearbyConstructibleStatement` ([statement](FiniteNearbyStalkReductionStatement.md),
module `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionStatement`) as
`Langlands.Henniart.Laumon.strictChartNearbyConstructible`, at its universe parameter `u`. The
statement is Deligne's finiteness theorem for nearby cycles (SGA 4½, *Th. finitude*,
Théorème 3.2, p. 244) for strict charts with finite coefficients: for a finite field `k`, a chart
`f : X ⟶ Spec A` with `ι : A →+* R^nr`, `R^nr = endStrictRing k`, whose strict chart
`X^nr = strictChart ι f` is locally of finite type and quasi-compact over `Spec R^nr`, and a
finite discrete ring `T` in which `ringChar k` is invertible, the nearby cycles of
`traitNearbyModel ι f` carry bounded constructible complexes of `T̲`-modules on `X^nr` to
bounded constructible complexes on the special fibre.

The proof does not follow Deligne's argument. weil-conjectures proves the finiteness theorem for
models of finite type over `Spec κ⟦t⟧`, `κ` separably closed
(`NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite`). The proof here
transfers it to `R^nr` along the embedding `ι' = strictTraitCompletion k : R^nr ⟶ κ⟦t⟧` of the
module `Langlands.Correspondence.Laumon.StrictTraitCompletion`, `κ = endConstants k`, by the
invariance of nearby cycles under change of strictly henselian trait (SGA 4½, *Th. finitude*,
Proposition 3.7, p. 247). The version used is
`isIso_pullbackExchange_app_of_isPullback_trait_finite` of weil-conjectures. One of its
hypotheses, not required by Proposition 3.7, is that the maximal ideal of the source trait
generates that of the target; `StrictTraitCompletion` supplies it for `ι'`. That theorem also
needs a separated total space, so the proof first restricts to the members of a finite affine
open cover.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

- `exists_affineOpens_cover_of_compactSpace`: a quasi-compact scheme is covered by finitely many
  affine opens `V : Fin n → Y.affineOpens`.
- `ker_constantCoeff_eq_maximalIdeal`: the kernel of the constant coefficient
  `κ⟦t⟧ ⟶ κ` is the maximal ideal of `κ⟦t⟧`, for a field `κ`.
- `boundedConstructible_geometricNearbyCycles_of_traitEmbedding`: let `T` be a finite discrete
  ring, `R₁` a strictly henselian discrete valuation ring and `κ` a separably closed field, with a
  prime `p` invertible in `T` dividing every natural number that vanishes in the residue field of
  `R₁` or in `κ`, and with `HasInvertibleExponent (ULift T) (Spec κ)`. Let `ι : R₁ ⟶ κ⟦t⟧` be an
  injective local homomorphism whose image of the maximal ideal of `R₁` generates that of
  `κ⟦t⟧`, and let `a₁ : R₁ ⟶ Ω₁` be an injective map into an algebraically closed field, algebraic,
  with `c : Ω₁ ⟶ Ω₂ = traitGenericField κ` and `c ∘ a₁ = (κ⟦t⟧ ⟶ Ω₂) ∘ ι`. Let `N` be a model
  whose total space is locally of finite type, quasi-compact and separated over `Spec R₁` along
  `q₁`, whose generic fibre `N.j` is the pullback of `q₁` along `Spec a₁`, and whose special
  fibre `N.i` is the pullback of `q₁` along `Spec κ ⟶ Spec R₁` given by
  `constantCoeff ∘ ι`. Then the geometric nearby cycles `N.geometric.nearbyCycles` (those of the
  model with `ε = j`) carry bounded constructible complexes of `T̲`-modules to bounded
  constructible complexes.
- `strictChartSpecialConstants ι f`: the special fibre `strictChartSpecial ι f ⟶ Spec κ`, the
  projection to `Spec (R^nr/(t))` followed by `Spec` of the inverse of
  `strictTraitResidueEquiv k`.
- `isPullback_strictChartSpecialConstants`: the special fibre of `X^nr` is the pullback of the
  structure map `strictChartStructure ι f` along `Spec κ ⟶ Spec R^nr` given by
  `constantCoeff ∘ ι'`, with the projection `strictChartSpecialConstants ι f`.
- `boundedConstructible_algebraicTraitNearbyCycles`: for `f` with `strictChartStructure ι f`
  locally of finite type and quasi-compact, `T` finite discrete with `ringChar k` invertible and
  `K` bounded constructible on `X^nr`, the nearby cycles of the model
  `algebraicTraitNearbyModel ι f` (generic fibre over `Ω_a = algebraicGenericClosure k`) of `K`
  are bounded constructible.
- `strictChartNearbyConstructible : StrictChartNearbyConstructibleStatement`.

## Proofs

**Change of trait.** In `boundedConstructible_geometricNearbyCycles_of_traitEmbedding`, let `Z`
be the pullback of `q₁` along `Spec ι : Spec κ⟦t⟧ ⟶ Spec R₁`, with projections `gt : Z ⟶ N.total`
and `q₂ : Z ⟶ Spec κ⟦t⟧`; `q₂` is locally of finite type, quasi-compact and separated by base
change. Let `j₂ : G₂ ⟶ Z` be the pullback of `q₂` along the geometric generic point
`traitGenericPoint κ`. The special fibre `N.i` lifts to `i₂ : Y' ⟶ Z`, and the pasting lemma
`IsPullback.of_right` shows that `i₂` is the pullback of `q₂` along `traitClosedPoint κ`. The
generic fibre `G₂` maps to `N.generic` through the pullback square of `N.j`, using
`c ∘ a₁ = (κ⟦t⟧ ⟶ Ω₂) ∘ ι`. This gives the model `M = (Z, G₂, j₂, i₂, j₂)`, which is a trait model
over `Spec κ⟦t⟧` (`IsTraitModel`), and a morphism of models `φ : M ⟶ N.geometric` over `gt` and
`𝟙 Y'`.

- The nearby cycles of `M` preserve bounded constructible complexes
  (`NearbyCyclesModel.preservesBoundedConstructible_of_isTraitModel_of_finite`, with the
  identification `ε = j₂ ≫ 𝟙`), so `Ψ_M(L(gt)^* B)` is bounded constructible
  (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`).
- The pullback exchange of `φ` at `B` is invertible by
  `isIso_pullbackExchange_app_of_isPullback_trait_finite`, applied to `R₂ = κ⟦t⟧`, `Ω₂`, the
  constant coefficient `b₂` (whose kernel is the maximal ideal by
  `ker_constantCoeff_eq_maximalIdeal`) and the cartesian squares above. Its hypothesis that the
  restriction `L(N.j)^* B` is bounded below of étale origin comes from
  `boundedConstructible_iff_of_finite`, since `L(N.j)^* B` is bounded constructible.

The source of this exchange is `L(𝟙)^* Ψ_{N.geometric}(B)`, isomorphic to
`Ψ_{N.geometric}(B)` by `leftDerivedUpperStarId`, and bounded constructibility is closed under
isomorphisms.

**The strict chart.** In `boundedConstructible_algebraicTraitNearbyCycles`, the strict chart
`X^nr` is locally noetherian and quasi-compact, and so is its special fibre, which is therefore a
noetherian space. Cover `X^nr` by finitely many affine opens `V a`
(`exists_affineOpens_cover_of_compactSpace`). By `boundedConstructible_of_openCover`
(weil-conjectures) it suffices that the restriction of `Ψ(K)` to each preimage `i⁻¹(V a)` in the
special fibre is bounded constructible. The pullback exchange of the restriction of the model
`M_a = algebraicTraitNearbyModel ι f` to `V a` is invertible
(`NearbyCyclesModel.isIso_pullbackExchange_restrictHom`), so that restriction is isomorphic to
the geometric nearby cycles of `M_a.restrict (V a)` at the restriction of `K`. The structure map
`V a ⟶ Spec R^nr` is affine, hence separated, and it is locally of finite type and
quasi-compact. The change of trait applies with `R₁ = R^nr`, `ι = ι'`, `Ω₁ = Ω_a`,
`a₁ : R^nr ⟶ K^nr ⟶ Ω_a` and `c = algebraicCompletionHom k`, using:

- `strictTraitCompletion_injective`, `isLocalHom_strictTraitCompletion` and
  `maximalIdeal_powerSeries_eq_map_strictTraitCompletion` for `ι'`;
- `injective_strictRing_algebraicGenericClosure`, `isAlgebraic_strictRing_algebraicGenericClosure`
  (module `Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof`) and the square
  `algebraicCompletionHom_comp_strict` for `a₁` and `c`;
- `p = ringChar k`, which is prime since `k` is finite, with `ringChar_dvd_of_residueField` and
  `ringChar_dvd_of_endConstants`; `HasInvertibleExponent` for `Spec κ` follows from the
  characteristic of `κ` (`HasInvertibleExponent.spec_of_charP`);
- for the generic fibre, the restriction square `isPullback_morphismRestrict` pasted with
  `isPullback_algebraicTraitNearbyModel_j`; for the special fibre, the restriction square pasted
  with `isPullback_strictChartSpecialConstants`.

**The statement.** The generic-fibre comparison `nearbyGenericFibreComparison` from the nearby
cycles of `traitNearbyModel ι f` (generic fibre over `Ω_s`) to those of
`algebraicTraitNearbyModel ι f` is invertible by `nearbyGenericFibreComparison_spec` (module
`Langlands.Correspondence.Laumon.NearbyGenericFibreProof`), and
`boundedConstructible_algebraicTraitNearbyCycles` concludes.

## References

- P. Deligne, *Théorèmes de finitude en cohomologie ℓ-adique*, in *Cohomologie étale*
  (SGA 4½), Lecture Notes in Mathematics 569, Springer (1977), Théorème 3.2, p. 244 (finiteness
  of nearby cycles) and Proposition 3.7, p. 247 (invariance under change of strictly henselian
  trait).
