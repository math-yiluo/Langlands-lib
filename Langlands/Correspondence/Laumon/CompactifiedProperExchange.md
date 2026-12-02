# The proper exchange for a compactification, from the adic proper exchange

The module `Langlands.Correspondence.Laumon.CompactifiedProperExchange`, namespace
`Langlands.Henniart.Laumon`, proves the first conjunct of the conclusion of
`IsolatedNearbyCyclesSummandStatement` under the hypothesis
`H : VanishingCyclesAdicProperExchangeStatement`. For a prime `ℓ` invertible on the strict
trait and a strict chart of `Y` of finite type over it, the proper exchange
`Ψ_Y(Rḡ_* j_! K) ⟶ Rḡ_{s*} Ψ_Z(j_! K)` of a compactification `X ⟶[j] Z ⟶[ḡ] Y` is an
isomorphism at every bounded constructible `ℚ̄_ℓ`-complex `K` on the strict chart of `X`.

It imports `Langlands.Correspondence.Laumon.StrictChartFibreSquares`,
`Langlands.Correspondence.Laumon.ZeroExtensionBoundedConstructible`,
`Langlands.Correspondence.Laumon.VanishingCycles` and, from weil-conjectures,
`WeilConjectures.Tactic.ExactModProofs`.

## Setting

`k` is a field and `ι : A →+* endStrictRing k` a ring homomorphism. For `f : X ⟶ Spec A`, the
strict chart `strictChart ι f` is the base change of `X` to the strict trait `S^nr`, with
structure morphism `strictChartStructure ι f`, special fibre `strictChartSpecial ι f` and trait
nearby model `traitNearbyModel ι f` (module `Langlands.Correspondence.Laumon.NearbyCycles`).
For `g : Y ⟶ Spec A`, `h : X ⟶ Y` and a compactification `c : Compactification h` (an open
immersion `c.i : X ⟶ Z` followed by a proper `c.g : Z ⟶ Y`), the module
`Langlands.Correspondence.Laumon.IsolatedNearbyCycles` defines the zero extension
`compactifiedZeroExtension ι Λ g c K = j_! K` to the strict chart of `Z` and the proper exchange
`compactifiedProperExchange ι Λ g c K`, the component at `j_! K` of the pushforward exchange
`(traitNearbyModelMap ι c.g rfl).pushforwardExchange Λ` of the model morphism of `ḡ = c.g`.

`ℚ̄_ℓ` is the condensed ring `Profinite.padicAlgClRingObj ℓ`. As in `IsolatedNearbyCycles`, the
module switches off the weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and takes the derived categories of
the local instance `HasDerivedCategory.ofIsGrothendieckAbelian` (priority 20000).

## Contents

- `locallyOfFiniteType_strictChartStructure_of_isProper`,
  `quasiCompact_strictChartStructure_of_isProper`: for `u : X₁ ⟶ X₂` proper with
  `u ≫ f₂ = f₁`, if the strict chart of `X₂` is locally of finite type (respectively
  quasi-compact) over the strict trait, so is the strict chart of `X₁`.
- `noetherianSpace_strictChart`: a strict chart that is locally of finite type and quasi-compact
  over the strict trait is a noetherian topological space.
- `isIso_app_of_eq`: a component `α.app K` of a natural transformation is an isomorphism if it
  equals an isomorphism `f`.
- `isIso_pushforwardExchange_of_adicProperExchange`: under `H`, for a prime `ℓ` with
  `ringChar k ≠ ℓ`, strict charts of finite type, a proper morphism `a` of strict charts with a
  morphism of trait nearby models `φ` over it (`φ.total = a`) whose special square `hi` and
  geometric generic square `hε` are pullbacks, the component of `φ.pushforwardExchange ℚ̄_ℓ` at
  every bounded constructible `K` is an isomorphism.
- `boundedConstructible_compactifiedZeroExtension`: if the strict chart of `Y` is locally of
  finite type and quasi-compact over the strict trait, then `compactifiedZeroExtension ι Λ g c K`
  is bounded constructible whenever `K` is.
- `isIso_compactifiedProperExchange_of_adicProperExchange`: under `H`, for a prime `ℓ` with
  `ringChar k ≠ ℓ`, if the strict chart of `Y` is locally of finite type and quasi-compact over
  the strict trait, then
  `IsIso (compactifiedProperExchange ι (Profinite.padicAlgClRingObj ℓ) g c K)` for every bounded
  constructible `K`. This is the first conjunct of the conclusion of
  `IsolatedNearbyCyclesSummandStatement`; its hypotheses are among those of that statement.

## Proofs

**Charts.** `strictChartMap_structure ι u hu` writes the structure morphism of the chart of `X₁`
as `strictChartMap ι u hu ≫ strictChartStructure ι f₂`. The chart map of a proper `u` is proper
(the instance `isProper_strictChartMap` of `StrictChartFibreSquares`), hence locally of finite
type and quasi-compact, and both properties are stable under composition. For
`noetherianSpace_strictChart`, the chart is locally noetherian, being locally of finite type over
the spectrum of the discrete valuation ring `endStrictRing k`
(`LocallyOfFiniteType.isLocallyNoetherian`), and compact, being quasi-compact over an affine
scheme (`QuasiCompact.compactSpace_of_compactSpace`). So it is a noetherian scheme, whose
underlying space is noetherian.

**`isIso_pushforwardExchange_of_adicProperExchange`.** The second part of `H`, applied to `a`,
`a'`, `φ`, `hφ`, `hi`, `hε` and `K`, gives a morphism of vanishing-cycles triangles `θ` with
`θ.hom₂ = (φ.pushforwardExchange ℚ̄_ℓ).app K` and `IsIso θ.hom₂`; `isIso_app_of_eq` turns these into
`IsIso ((φ.pushforwardExchange ℚ̄_ℓ).app K)`. The type obtained this way and the goal differ only in
proof terms inside implicit arguments: `VanishingCyclesAdicProperExchangeStatement` and this
module elaborate some instance arguments by different proofs. The tactic `exact_mod_proofs` of
weil-conjectures closes the goal by casting along these proofs; a direct `exact` runs out of time
checking that the two types are definitionally equal.

**`boundedConstructible_compactifiedZeroExtension`.** The chart lemmas for the proper
`c.g : Z ⟶ Y` show that the strict chart of `Z` is locally of finite type and quasi-compact over
the strict trait, so it is a noetherian space (`noetherianSpace_strictChart`), and
`boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace` applies to the open
immersion of charts.

**`isIso_compactifiedProperExchange_of_adicProperExchange`.** By the chart lemmas, the strict
chart of `Z` is of finite type over the strict trait. Apply
`isIso_pushforwardExchange_of_adicProperExchange` with `ι₁ = ι₂ = ι`, the proper chart map
`strictChartMap ι c.g rfl`, the special chart map `strictChartSpecialMap ι c.g rfl`, the model
morphism `traitNearbyModelMap ι c.g rfl`, the Cartesian squares
`isPullback_strictChartSpecialMap` and `isPullback_traitNearbyGenericMap` of
`StrictChartFibreSquares`, and the bounded constructible complex `j_! K`
(`boundedConstructible_compactifiedZeroExtension`). After unfolding `compactifiedProperExchange`,
the result and the goal again differ only in proof terms, and the weil-conjectures tactic
`cast_proofs` closes the goal; it casts along one pair of differing proofs at a time, which keeps
the kernel check small where the single cast of `exact_mod_proofs` does not.

## Provenance

In the proof of Lemme (2.5.3.2), G. Laumon first reduces to the case of a proper `h` and then
uses the proper exchange on the generic-fibre complex. The first conjunct of
`IsolatedNearbyCyclesSummandStatement` makes this step explicit on the compactification by
taking the exchange for `ḡ` at `j_! K`. See *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210,
printed p. 167, literature id `laumon-1987-fourier-weil`.

The torsion-coefficient source for proper exchange is SGA 7 II, Exposé XIII, (2.1.7.1),
printed p. 101, with the prime-to-residue-characteristic coefficient convention of (2.1.1),
printed p. 98. See P. Deligne, *Le formalisme des cycles évanescents*, Lecture Notes in
Mathematics 340, Springer, 1973, 82–115, literature id
`deligne-1973-sga7-xiii-cycles-evanescents`. The Lean proof uses the adic premise
`VanishingCyclesAdicProperExchangeStatement` with the Cartesian squares from
`StrictChartFibreSquares` and the bounded constructibility of `j_! K`.

## Axioms

The theorems use only `propext`, `Classical.choice` and `Quot.sound`, as checked with
`#print axioms`. The two main theorems take `VanishingCyclesAdicProperExchangeStatement` as an
explicit hypothesis.
