# Laumon's Lemme (2.5.3.2) from proper exchange, finiteness and an isolated support

The module `Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReduction`, namespace
`Langlands.Henniart.Laumon`, proves `IsolatedNearbyCyclesSummandReductionStatement` (module
`Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement`): the three
statements

- `VanishingCyclesAdicProperExchangeStatement` (proper exchange of vanishing cycles with
  `ℓ`-adic coefficients, with SGA 7 XIII (2.1.7.1) as the torsion-coefficient source),
- `StrictNearbyCyclesBoundedConstructibleStatement` (nearby cycles of bounded constructible
  `ℚ̄_ℓ`-complexes on the strict charts are bounded constructible, with SGA 4½ *Th. finitude*
  Théorème 3.2 as the torsion-coefficient precedent),
- `IsolatedSupportCounitSplitStatement` (the stalk at an isolated point of the support splits
  off the stalk of a proper direct image)

imply `IsolatedNearbyCyclesSummandStatement` (Laumon 1987, Lemme (2.5.3.2), module
`Langlands.Correspondence.Laumon.IsolatedNearbyCycles`). The proof takes these three statements as
hypotheses `H`, `I3` and `I2`.

It imports `Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement`,
`Langlands.Correspondence.Laumon.CompactifiedProperExchange`,
`Langlands.Correspondence.Laumon.CompactifiedNearbyComparison`,
`Langlands.Correspondence.Laumon.NearbyStalkInertia` and, from weil-conjectures,
`WeilConjectures.SixFunctors.NearbyCycles.OpenExchange`.

## Setting

`k` is a field and `ι : A →+* endStrictRing k` a ring homomorphism. For `f : X ⟶ Spec A`, the
strict chart `strictChart ι f` is the base change of `X` to the strict trait `S^nr`; its special
fibre `strictChartSpecial ι f` (written `X_s`) is the fibre over the special point
`strictTraitSpecialPoint k : Spec (strictResidueRing k) ⟶ S^nr`, and `traitNearbyModel ι f` is
its trait nearby model, with nearby cycles functor `Ψ_X`. For `u : X₁ ⟶ X₂` over `Spec A`, the
maps `strictChartMap`, `strictChartSpecialMap` and the model morphism `traitNearbyModelMap` are
those of `Langlands.Correspondence.Laumon.IsolatedNearbyCycles`. For `g : Y ⟶ Spec A`,
`h : X ⟶ Y` and a compactification `c : Compactification h` (an open immersion
`c.i : X ⟶ Z` followed by a proper `c.g : Z ⟶ Y`), `compactifiedZeroExtension ι Λ g c K` is the
zero extension `j_! K` to the strict chart of `Z`, and `isolatedNearbyStalkRestriction` is the
restriction from the target nearby stalk at `h_s(x)` to the source nearby stalk `Ψ_X(K)_x`.

`ℚ̄_ℓ` is the condensed ring `Profinite.padicAlgClRingObj ℓ`. As in `IsolatedNearbyCycles`, the
module switches off the weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and takes the derived categories of
the local instance `HasDerivedCategory.ofIsGrothendieckAbelian` (priority 20000).

## Contents

**The residue field of the strict trait.**

- `strictResidueField k`: the field structure `Ideal.Quotient.field` on
  `strictResidueRing k = endStrictRing k ⧸ strictMaximalIdeal k`, the quotient by the maximal
  ideal `(t)` (instance `strictMaximalIdeal_isMaximal`). It is a definition, not an instance.
- `ringChar_strictResidueRing`: `ringChar (strictResidueRing k) = ringChar k`.

**Special fibres.**

- `strictChartSpecialStructure ι f`: the structure morphism `X_s ⟶ Spec (strictResidueRing k)`
  of the special fibre, the second projection of the fibre product.
- `isProper_strictChartSpecialMap`, `isOpenImmersion_strictChartSpecialMap`: the map of special
  fibres of a proper morphism (of an open immersion) is proper (an open immersion).
- `strictChartSpecialMap_point`: the map of special fibres commutes with the structure
  morphisms to the residue field.
- `jacobsonSpace_strictChartSpecial`: if the strict chart is locally of finite type over the
  strict trait, its special fibre is a Jacobson space.
- `isClosed_singleton_strictChartSpecialMap`: for an open immersion `u` and a strict chart of
  `X₂` locally of finite type, the map of special fibres sends closed points of the special
  fibre of `X₁` to closed points of the special fibre of `X₂`.

**Compactifications.**

- `isIso_pullbackExchange_compactificationOpen`: the pullback exchange
  `Ls_i^* Ψ_Z ⟶ Ψ_X Lj^*` of the model morphism `traitNearbyModelMap ι c.i _` of the open
  immersion `j : X^nr ⟶ Z^nr` is an isomorphism (nearby cycles commute with open restriction).
- `isZero_compactifiedNearbyStalk`: for a geometric point `w` of `X_s`, if the stalk
  `Lw^* Ψ_X(K)` vanishes, so does the stalk of `Ψ_Z(j_! K)` at `w ≫ s_i`, where `s_i : X_s ⟶ Z_s`
  is the map of special fibres of `c.i`.
- `strictChartSpecialMap_compactification_apply`: `s_g (s_i p) = h_s p` for every point `p` of
  `X_s`.

**Main theorems.**

- `isSplitEpi_isolatedNearbyStalkRestriction`: under `I3` and `I2`, for a prime `ℓ`, a finite
  field `k` with `ringChar k ≠ ℓ`, a strict chart of `Y` locally of finite type, quasi-compact
  and separated over the strict trait, a bounded constructible `K` on the strict chart of `X`
  such that `compactifiedProperExchange ι ℚ̄_ℓ g c K` is an isomorphism, and a geometric point
  `x` of `X_s` with the closedness and isolation hypotheses of the third claim of
  `IsolatedNearbyCyclesSummandStatement`, `isolatedNearbyStalkRestriction ι ℚ̄_ℓ g c x K` is a
  split epimorphism.
- `isolatedNearbyCyclesSummandReduction : IsolatedNearbyCyclesSummandReductionStatement`.

## Proofs

**Residue field.** The characteristic is that of `k` because the ring homomorphism
`strictResidueBaseHom k : k →+* strictResidueRing k` from a field is injective
(`charP_of_injective_ringHom`). For finite `k`, `isSepClosed_strictResidueRing` from
`NearbyStalkInertia` gives separable closedness. It identifies the residue field with the
algebraically closed field `endConstants k` via `strictConstantsResidueEquiv k`.

**Special fibres.** `isPullback_strictChartSpecialMap` (module
`Langlands.Correspondence.Laumon.StrictChartFibreSquares`) exhibits the map of special fibres as a
base change of the chart map, which is proper (`isProper_strictChartMap`) or an open immersion
(`isOpenImmersion_strictChartMap`) with `u`; both properties are stable under base change. The
structure morphism of the special fibre is a base change of that of the chart, so it is locally of
finite type; the spectrum of a field is a Jacobson space (a field is a Jacobson ring, every prime
ideal being maximal), and `LocallyOfFiniteType.jacobsonSpace` makes the special fibre a Jacobson
space. In `isClosed_singleton_strictChartSpecialMap`, the preimage of the closed points of the
Jacobson space `(X₂)_s` under the open embedding `(X₁)_s ⟶ (X₂)_s` is the set of closed points of
`(X₁)_s` (`Topology.IsOpenEmbedding.preimage_closedPoints`), which contains `p`.

**Pullback exchange.** `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isOpenImmersion` of
weil-conjectures applies: the morphism of total spaces is the open immersion `strictChartMap ι c.i _`,
and the square of geometric generic fibres is Cartesian (`isPullback_traitNearbyGenericMap`). In
`isZero_compactifiedNearbyStalk`, the stalk `L(w ≫ s_i)^* Ψ_Z(j_! K)` is isomorphic to
`Lw^* Ls_i^* Ψ_Z(j_! K)` (`leftDerivedUpperStarComp`), then by the pullback exchange to
`Lw^* Ψ_X(Lj^* j_! K)`, and by the inverse of the unit `K ⟶ Lj^* j_! K` of the adjunction
`j_! ⊣ Lj^*` (an isomorphism for the open immersion `j`) to `Lw^* Ψ_X(K)`, which is zero.

**`isSplitEpi_isolatedNearbyStalkRestriction`.** By definition,
`isolatedNearbyStalkRestriction ι ℚ̄_ℓ g c x K` is the composite of

1. the stalk at `h_s(x)` of `compactifiedProperExchange ι ℚ̄_ℓ g c K`, an isomorphism by
   hypothesis;
2. the isomorphism `leftDerivedUpperStarCompOfEq` for `(x ≫ s_i) ≫ s_g = x ≫ h_s`;
3. the stalk at `x ≫ s_i` of the counit `Ls_g^* Rs_{g*} G ⟶ G` for `G = Ψ_Z(j_! K)`;
4. the isomorphism `leftDerivedUpperStarComp` for `x` and `s_i`;
5. the stalk at `x` of the pullback exchange of `traitNearbyModelMap ι c.i _`, an isomorphism by
   `isIso_pullbackExchange_compactificationOpen`;
6. the stalk at `x` of `Ψ_X` applied to the inverse of the unit `K ⟶ Lj^* j_! K`.

A composite of split epimorphisms is a split epimorphism, and isomorphisms are split
epimorphisms, so it remains to see that map 3 is a split epimorphism. This is
`IsolatedSupportCounitSplitStatement` applied with

- `κ = strictResidueRing k` with the field structure `strictResidueField k`, separably closed by
  `isSepClosed_strictResidueRing`, with `ringChar κ ≠ ℓ` by `ringChar_strictResidueRing`;
- `Z = Z_s`, `Y = Y_s` with the structure morphisms `strictChartSpecialStructure`, and
  `p = s_g`, proper by `isProper_strictChartSpecialMap`, with `s_g ≫ sY = sZ` by
  `strictChartSpecialMap_point`. The strict chart of `Z` is locally of finite type and
  quasi-compact over the strict trait by `locallyOfFiniteType_strictChartStructure_of_isProper`
  and `quasiCompact_strictChartStructure_of_isProper`, and separated because its structure
  morphism is `strictChartMap ι c.g rfl ≫ strictChartStructure ι g`
  (`strictChartMap_structure`), a composite of separated morphisms; the special fibres inherit
  these properties by base change;
- `G = Ψ_Z(j_! K)`, bounded constructible by `StrictNearbyCyclesBoundedConstructibleStatement`
  applied to `compactifiedZeroExtension ι ℚ̄_ℓ g c K`, which is bounded constructible by
  `boundedConstructible_compactifiedZeroExtension`;
- the geometric point `z = x ≫ s_i`, whose image point `s_i(x)` is closed by
  `isClosed_singleton_strictChartSpecialMap`.

For the isolation hypothesis, let `U` be the open of `X_s` given for `x` and take its image
`s_i ''ᵁ U`, an open of `Z_s` containing `s_i(x)`. Let `w : Spec Ω ⟶ Z_s` be a geometric point
whose image lies in `s_i ''ᵁ U`, say equal to `s_i(a)` with `a ∈ U`, with `s_g(w) = s_g(s_i(x))` and
`w ≠ s_i(x)`. Since `Spec Ω` has one point, the image of `w` lies in the range of the open immersion
`s_i`, and `w = w' ≫ s_i` for `w' = IsOpenImmersion.lift s_i w _`. Injectivity of `s_i` gives
`w' = a ∈ U`; `strictChartSpecialMap_compactification_apply` turns `s_g(s_i(w')) = s_g(s_i(x))`
into `h_s(w') = h_s(x)`; and `w' ≠ x` because `s_i(w') ≠ s_i(x)`. The isolation hypothesis on `x`
then makes `Lw'^* Ψ_X(K)` zero, and `isZero_compactifiedNearbyStalk` makes the stalk of `G` at
`w = w' ≫ s_i` zero.

**`isolatedNearbyCyclesSummandReduction`.** After introducing the three hypotheses and the data of
`IsolatedNearbyCyclesSummandStatement`, the first conjunct is
`isIso_compactifiedProperExchange_of_adicProperExchange` (module
`Langlands.Correspondence.Laumon.CompactifiedProperExchange`), the second is
`isIso_compactifiedNearbyComparison` (module
`Langlands.Correspondence.Laumon.CompactifiedNearbyComparison`), using that the map of generic
fibres of `h` is proper, and the third is `isSplitEpi_isolatedNearbyStalkRestriction`, using the
first. The types of these results and the conjuncts of the goal differ in proof terms inside
implicit arguments, elaborated in different modules; the tactic `exact_mod_proofs` of
weil-conjectures closes each conjunct by casting along these proofs, where a direct `exact` runs
out of time checking definitional equality.

## Source

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), Lemme (2.5.3.2), printed p. 167, reduces to proper `h` and then
applies proper exchange to nearby cycles. The Lean reduction implements this step on the
compactification and applies `VanishingCyclesAdicProperExchangeStatement` to the extended
complex. The torsion-coefficient exchange is SGA 7 XIII (2.1.7.1), printed p. 101, with
coefficients as in (2.1.1), printed p. 98. Laumon's last step splits the stalk off the
cohomology of the geometric fibre. In Lean this step is the input
`IsolatedSupportCounitSplitStatement`, and open restriction transfers the isolation hypothesis
from `X_s` to `Z_s`.

Deligne's SGA 4½ *Th. finitude* Théorème 3.2, printed p. 244, gives constructibility for nearby
cycles over a strictly henselian trait with torsion coefficients as in §3.1. The proof uses
`StrictNearbyCyclesBoundedConstructibleStatement` for bounded constructibility with `ℚ̄_ℓ`
coefficients.
