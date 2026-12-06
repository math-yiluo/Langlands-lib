# The nearby stalk as morphisms on the geometric generic fibre

The module `Langlands.Correspondence.Laumon.TraitNearbySectionsHom` constructs, for a
chart over the strict trait, the map from morphisms on the geometric generic fibre into
morphisms into the stalk of the nearby cycles, shows that it intertwines the arithmetic
actions, and shows that it is bijective on the identity chart of the end trait over a
finite field. In cohomological terms (through `schemeSectionsHomEquiv` of the module
`Langlands.Correspondence.Laumon.SchemeSectionsHom`) this is the map
`Hⁿ(𝒳_η̄, P) ⟶ Hⁿ(Ψ(B^nr)_x)`. By SGA 7 XIII (2.1.4), the stalk of the nearby cycles at a
geometric point `x` of the special fibre is the cohomology of the geometric generic fibre
of the strict localization of `X` at `x`; under this description the map is the
restriction from the whole geometric generic fibre to that of the strict localization at
`x`. For a general chart it need not be bijective: for two disjoint copies of the trait
with constant coefficients it projects the degree-zero sections onto one summand. For the
identity chart of the end trait over a finite field, with `x` the closed point
(`finiteFourierTargetPoint`), the strict localization at `x` is the whole strict trait,
and the map is bijective (`bijective_genericToNearbyStalkHom`): the nearby cycles at the
closed point compute the cohomology of the geometric generic fibre, as used in Laumon
1987, (2.3.3.1).

## Setting

Let `ι : A →+* endStrictRing k` and `f : X ⟶ Spec A` be a chart, and let
`M = traitNearbyModel ι f` be its nearby-cycles model: the total space `X^nr`, the
geometric generic fibre `j : 𝒳_η̄ ⟶ X^nr`, the special fibre
`i : strictChartSpecial ι f ⟶ X^nr`, and `ε : 𝒳_η̄ ⟶ X^nr`. For a complex `B` on `X`,
put `P = Lε^* B^nr` with `B^nr = strictChartPullback Λ ι f B`; the nearby cycles are
`chartNearbyCycles Λ ι f B = Li^* Rj_* P`.

## Declarations

- `whisker_comp_app_comp_map`: an identity in an arbitrary category computing the
  component of a composite of whiskered natural transformations of the shape of
  `NearbyCyclesModel.Hom.pullbackExchange`, followed by the image of a morphism. It is
  proved by `simp` with the component lemmas of whiskering and composition.
- `traitNearbyGenericTransport Λ f B σ hσ : Lg_σ^* P ⟶ P`: the arithmetic transport on
  the geometric generic fibre, for `σ` in the Galois group of `endGenericClosure k` over
  `endField k` fixing `ι`. It is the pullback comparison of the square `ε ∘ g_σ = s_σ ∘ ε`
  (`commSq_ε` of `traitNearbyModelGalois f σ hσ`) followed by `Lε^*` of the canonical map
  `Ls_σ^* B^nr ⟶ B^nr` coming from `strictChartGalois_projection`.
- `nearbyCyclesAction_eq_exchange_comp`: `nearbyCyclesAction Λ f B σ hσ` is the pullback
  comparison of the special fibres (`commSq_i`) followed by `Li^*` of the base change
  morphism of the geometric generic fibres (the mate of the pullback comparison of
  `commSq_j`) and of `Rj_*` of the generic transport. The proof unfolds
  `nearbyCyclesAction` and `NearbyCyclesModel.Hom.pullbackExchange` and applies
  `whisker_comp_app_comp_map`.
- `genericToNearbyHom Λ f B n w`: for `w : Lπ^*(Λ[-n]) ⟶ P` on `𝒳_η̄`, the morphism
  `Lπ^*(Λ[-n]) ⟶ Rj_* P` adjoint to `w` (`schemeSectionsLift`), restricted along `i`
  (`schemeSectionsRestrict`); its target is `chartNearbyCycles Λ ι f B`.
- `genericToNearbyHom_action`: `genericToNearbyHom` sends
  `(w restricted along g_σ) ≫ traitNearbyGenericTransport` to
  `(genericToNearbyHom w restricted along s_σ) ≫ nearbyCyclesAction`. The proof combines
  `schemeSectionsLift_action` for the square `commSq_j`, `schemeSectionsRestrict_action`
  for `commSq_i`, and `nearbyCyclesAction_eq_exchange_comp`.
- `genericToNearbyStalkHom Λ f B x n w`: for a point `x : Spec F ⟶ strictChartSpecial ι f`,
  the restriction along `x` of `genericToNearbyHom w`, a morphism
  `Lπ^*(Λ[-n]) ⟶ Lx^* Ψ(B^nr)` into the stalk of the nearby cycles.
- `genericToNearbyStalkHom_action`: for `τ : F →+* F` with
  `x ≫ s_σ = Spec τ ≫ x`, `genericToNearbyStalkHom` sends
  `(w restricted along g_σ) ≫ traitNearbyGenericTransport` to
  `(genericToNearbyStalkHom w restricted along Spec τ) ≫ t_σ`, where
  `t_σ = pointStalkSemilinearTransport` of `nearbyCyclesAction`. This is the form of the
  stalk action under `pointSectionsHomEquiv` (`pointSectionsHomEquiv_pointStalkAction`).
  The proof rewrites with `genericToNearbyHom_action`, `schemeSectionsRestrict_action`
  for the square `x ≫ s_σ = Spec τ ≫ x`, and `pointStalkSemilinearTransport_eq`.
- `bijective_genericToNearbyStalkHom_of_restrict`: `genericToNearbyStalkHom` at `x` is
  bijective whenever restriction along `x ≫ i` is bijective on morphisms into `Rj_* P`.
  The adjoint step is bijective (`bijective_schemeSectionsLift`), and restricting along
  `i` and then along `x` is bijective by `bijective_schemeSectionsRestrict_restrict`.
- `bijective_genericToNearbyStalkHom`: over a finite field `k`, on the identity chart
  `𝟙 (Spec (endRing k))` with `ι = endStrictRingHom k`, and at the rational closed point
  `finiteFourierTargetPoint k`, the map `genericToNearbyStalkHom` is bijective for every
  complex `B` on `Spec (endRing k)` and every degree `n`. The hypothesis of
  `bijective_genericToNearbyStalkHom_of_restrict` follows from
  `bijective_schemeSectionsRestrict` and
  `isIso_specZCoefficientSections_traitStrictClosedPoint_unit` (module
  `Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso`): derived coefficient
  sections invert the unit of the restriction from the strict trait to its closed point.

## Implementation note

The same objects appear in different spellings in different modules: for instance
`chartNearbyCycles Λ ι f B` and `Li^* Rj_* P`, or the instance arguments recorded in
`nearbyCyclesAction` and in the lemmas of `SchemeSectionsHom`. Lean's definitional
unfolding does not terminate in practice when it compares such spellings under the
components of `pullbackSquareComparison`, `derivedUpperStarLowerStarAdjunction` or
`leftDerivedUpperStarCompOfEq`. The proofs of `nearbyCyclesAction_eq_exchange_comp`,
`genericToNearbyHom_action` and `bijective_genericToNearbyStalkHom_of_restrict`
therefore first prove the needed identity in the spelling of the general lemmas, then
close the goal with the tactic `exact_opaque` (module `Langlands.Tactic.ExactOpaque`),
which has the kernel check that the two propositions agree with these three constants
as parameters, so that they are never unfolded.
The bijectivity lemmas are proved for arbitrary schemes and complexes in
`SchemeSectionsHom` and only instantiated here, so that no rewriting happens inside the
specific derived-category terms.
