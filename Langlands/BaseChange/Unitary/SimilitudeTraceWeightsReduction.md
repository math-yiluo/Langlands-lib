# Reduction of the elementary trace weights to the Jacquet filtration

This module proves `PrincipalSeries.BorelData.elementaryTraceWeights_of`. The theorem
derives Labesse's elementary trace weights `PrincipalSeries.ElementaryTraceWeights R`
for a Borel datum `B` with torus coordinates `T` and root data `R` from separately stated
inputs. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. 61 (1990), states the result as Proposition 7 (p. 524) and proves it
on p. 525. That proof combines his Proposition 4, Casselman's theorem relating traces of
elementary functions to Jacquet modules, the exactness of the Jacquet functor, and
Casselman's description of the Jacquet module of an unramified principal series. The
module also contains general lemmas on traces along filtrations and on filtrations by
characters, which the reduction uses.

## Traces along filtrations

In the namespace `Langlands.ObjectRepFiltration`, `s` is a filtration of a representation
`R` of a group `G` with `n` graded pieces.

- `trace_stepEndomorphism_succ` and `trace_eq_sum_gradedEndomorphism`: an endomorphism
  preserving every step of the filtration has trace equal to the sum of its traces on the
  graded pieces. Each step adds the trace on one graded piece, by
  `LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ`.
- `finiteDimensional_of_graded`: if all graded pieces are finite-dimensional, so is `R`.
- `apply_mem_subrepresentation`: group elements preserve every step.
- `trace_gradedEndomorphism_of_equiv`: on a graded piece equivalent to the character
  representation of `ψ : G →* ℂˣ`, the element `g` has trace `ψ g`.
- `trace_eq_sum_character`: if the graded pieces are the characters `ψ i`, then `R` is
  finite-dimensional and `g` has trace `∑ i, ψ i g`.
- `pow_sub_one_eq_zero_of_graded`: if `g` acts trivially on every graded piece, then
  `(R.ρ g - 1) ^ n = 0`, since `R.ρ g - 1` lowers every step.

## Finite order and unipotence

- `Langlands.eq_one_of_pow_eq_one_of_isNilpotent_sub_one`: over `ℂ`, an endomorphism `f`
  with `f ^ N = 1` for some `N ≠ 0` and with `f - 1` nilpotent is the identity. The
  polynomial `X ^ N - 1` is separable, so `f` is semisimple. Then `f - 1` is semisimple and
  nilpotent, hence zero.
- `Langlands.exists_pow_eq_one_of_isCompact`: on a finite-dimensional smooth
  representation of a topological group, each element of a compact subgroup `C` acts with
  finite order. An open subgroup acts trivially
  (`exists_openSubgroup_trivial_of_finiteDimensional`). Its intersection with `C` is open
  in the compact group `C`, so it has finite index, and so does its normal core. The power
  of the element by the index of the normal core lies in the core.

## Elementary supports and tests

For a commutative torus, `PrincipalSeries.elementarySupport_eq_baseChange` identifies the
support `{k⁻¹ t m σ(k)}` of a Borel datum with the support
`BaseChange.elementarySupport B.level B.borel.M t σ = {k⁻¹ m t σ(k)}` of the general
elementary function. `PrincipalSeries.elementaryTest_eq_baseChange` identifies the
indicator `PrincipalSeries.elementaryTest` with `BaseChange.elementaryTest` for the Haar
measure `B.levelHaar`, whose value on the level is one (`levelHaar_level`).

## Filtrations by characters

`Langlands.HasCharacterFactors R ψ S` says that `R` has a filtration whose graded pieces are
the one-dimensional representations `ψ i`, with the index `i` running once through the set
`S`. The helpers `subrepresentationComap` and `subrepresentationMap` pull back and push
forward subrepresentations along intertwiners.

- `HasCharacterFactors.of_filtration`: from any filtration whose nonzero graded pieces are
  the characters `ψ (lab j)` with `lab` injective, deleting the zero pieces
  (`ObjectRepFiltration.zeroFactorDeletionTheorem`) gives character factors with labels in
  the range of `lab`.
- `HasCharacterFactors.of_injective`: an injective intertwiner into `R` gives character
  factors on its source with fewer labels. The proof intersects the filtration with the
  image. Each new graded piece embeds into the old one, which is one-dimensional, so it is
  zero or equivalent to it.
- `HasCharacterFactors.of_surjective`: a surjective intertwiner from `R` gives character
  factors on its target with fewer labels. The proof pushes the filtration forward. Each
  new graded piece is a quotient of the old one, so it is zero or equivalent to it.

## Jacquet modules of a Borel datum

In the namespace `PrincipalSeries.BorelData`:

- `hasWeylWeights_iff`: `B.HasWeylWeights χ V S` is
  `HasCharacterFactors (B.jacquet V) (fun w => B.borel.halfModulus * χ.weylCharacter w) S`.
- `hasWeylWeights_of_isSubquotient`: let the unipotent radical be a union of compact open
  subgroups (`Jacquet.Localization.IsLimitOfCompactSubgroups`). If `A` has Weyl weights
  labelled by `S` and `V` is a subquotient of `A`, then `V` has Weyl weights labelled by
  a subset of `S`. The Jacquet functor preserves injections
  (`Jacquet.Localization.map_injective_of_smooth`) and surjections
  (`Jacquet.Localization.map_surjective`), and the previous two transfer lemmas apply.
- `jacquet_apply_eq_one_of_hasWeylWeights`: suppose the Weyl group preserves the compact
  part of the torus and `V` has Weyl weights. Then the compact part of the torus acts
  trivially on the Jacquet module. The labelled characters are trivial there: the half
  modulus is trivial on compact open subgroups
  (`ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen`), and the Weyl conjugates of
  an unramified character are trivial on the compact part. So an element `k` of the
  compact part acts unipotently (`pow_sub_one_eq_zero_of_graded`) and with finite order
  (`exists_pow_eq_one_of_isCompact`), hence trivially.
- `trace_jacquet_eq_sum`: with Weyl weights labelled by a finite set `S`, a torus element
  `t` has trace `∑ w ∈ S, (δ^{1/2} χ^w)(t)` on the Jacquet module.
- `trace_elementaryJacquetAction_eq_sum`: with the same hypotheses as
  `jacquet_apply_eq_one_of_hasWeylWeights`, the same sum is the trace of
  `Jacquet.elementaryJacquetAction` on the vectors fixed by the compact part of the
  torus. The equivalence `Jacquet.Localization.trivialEquiv` identifies `B.jacquet V` with
  the coinvariants `Jacquet.action`. By the previous lemma every coinvariant is fixed.
- `torusAction_mem_level R`: the Weyl group preserves the compact part of the torus. The
  valuation coordinates are Weyl-equivariant (`RootData.valuation_equivariant`), and
  their kernel is the compact part (`TorusCoordinates.ker_valuation`).

## The reduction

`elementaryTraceWeights_of R hcomm hJac hU hadm hlevel htrace hdens` proves
`ElementaryTraceWeights R` under the following hypotheses:

- `hcomm`: the torus `B.borel.M` is commutative;
- `hJac : B.JacquetStatement`: each principal series has Weyl weights labelled by the
  whole Weyl group;
- `hU`: the unipotent radical is a union of compact open subgroups;
- `hadm`: every subquotient of a principal series is admissible;
- `hlevel`: at each regular torus point `t` there are a compact open level `J` and a
  subgroup `Nbar` with `Jacquet.IsElementaryTraceLevel B.level J B.borel.U B.borel.M Nbar t 1`;
- `htrace`: `Jacquet.ElementaryTraceStatement` holds for the measure `B.levelHaar`, every
  admissible smooth representation and every such level;
- `hdens`: at each regular torus point, the product of
  `Jacquet.elementaryTraceDensity` with the half modulus is `elementaryFactor R t`.

The proof follows Labesse's. Let `V` be a subquotient of `B.principalSeries χ`. By `hJac`
and `hasWeylWeights_of_isSubquotient`, `V` has Weyl weights labelled by a set of Weyl
elements, which is finite because it is indexed by `Fin m`. These labels are the
`labels` of `ElementaryTraceWeights`. Fix a regular `t` and the level from `hlevel`. The
support is open by `Jacquet.IsElementaryTraceLevel.isOpen_elementarySupport` and compact by
`BaseChange.isCompact_elementarySupport`. After the comparison of elementary tests,
`htrace` gives the distribution as the density times the trace of `t` on the fixed
coinvariants. `trace_elementaryJacquetAction_eq_sum` gives this trace, with the Weyl
invariance supplied by `torusAction_mem_level R`. The equation then follows from `hdens`.
