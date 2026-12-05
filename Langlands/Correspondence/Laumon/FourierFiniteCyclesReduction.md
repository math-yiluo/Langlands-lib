# Vanishing cycles of the Fourier transform at a finite target point, from its inputs

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesReduction`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesStalkIso`,
`FourierFiniteCyclesEquivariance`, `FourierFiniteCyclesNaturality`, `FourierLissityReduction`,
`NearbyStalkInertia` and `PointStalkVanishing` (all in `Langlands.Correspondence.Laumon`) and
`Lean.Meta.Tactic.Delta`.

It proves the Library statement `FourierFiniteVanishingCyclesReductionStatement` (module
`FourierFiniteCyclesReductionStatement`): five statements together imply
`FourierFiniteVanishingCyclesStatement` (Laumon, *Transformation de Fourier, constantes
d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.3.2) and
Proposition (2.3.2.1)). The five statements are:

1. `ArithmeticFourierTraitRestrictionStatement`: invertibility of the trait restriction map;
2. `VanishingCyclesNaturalProperExchangeStatement`: a natural, Galois-equivariant proper
   exchange of vanishing cycles (SGA 7 XIII (2.1.7.1));
3. `FiniteFourierChartAcyclicityStatement`: the vanishing cycles of the kernel vanish on the
   open `A × s̄`;
4. `PerverseFiniteTraitVanishingDegreeStatement`: the trait calculation for a perverse complex;
5. `TrivialCharacterFiniteChartAcyclicityStatement`: acyclicity of the kernel for the trivial
   character.

## Notation

`k` is a finite field, `ℓ` a prime different from its characteristic, `Λ` the condensed ring
`Profinite.padicAlgClRingObj ℓ` of `ℚ̄_ℓ`, `κ` a field over `k` and `a : κ`. `π` is the arithmetic
finite chart `fourierTraitProjection p b` over the trait `S_a`, `f₀` the identity chart of
`S_a` and `ι = endStrictRingHom κ`. `S`, `T` are vanishing-cycles maps on `π` and `f₀`, and `t`
a family of third components along the strict chart map of `π` over `f₀`. For a bounded
constructible complex `K` on the source line, `B` is its chart kernel, `B^nr` the strict
pullback of `B`, `K'` the transform, `x₁ = (∞, s̄)` and `x₂ = s̄`.

## Statements

- `isZero_pointStalkCohomology_iff_of_isIso`. An isomorphism `L(x₂)^* C₂ ⟶ L(x₁)^* C₁` between
  restrictions to points identifies the vanishing of the stalk cohomology
  `pointStalkCohomology` in each degree.
- `isZero_pointStalkCohomology_of_isZero` (private). The stalk cohomology of a zero complex at a
  point with values in the strict residue ring of a finite field vanishes in every degree.
- `isFiniteFourierExchangeThird_of_natural`. If `t` is a natural proper exchange for `S`, `T`
  (`IsNaturalVanishingCyclesProperExchange`), then `t (B^nr)` satisfies
  `IsFiniteFourierExchangeThird ℓ ψ a K`.
- `isFiniteFourierStalkComparison_of_exchange`. Let `T` be a system (`T.IsSystem`), `t` a natural
  proper exchange for `S`, `T`, and assume the trait restriction maps are invertible and the
  vanishing cycles of the kernel vanish on `A × s̄` for every `K`. Then the family
  `K ↦ t (B^nr)` satisfies `IsFiniteFourierStalkComparison ℓ ψ a S T` at every `K`.
- `finiteFourierStalkCohomology_concentrated`. Let `κ` be finite, `K` perverse and the stalk
  restriction `finiteFourierStalkRestriction ℓ T ψ a K t` an isomorphism. Assume statements (4)
  and (5). Then the stalk cohomology of `RΦ(B_K[1])` at `x₁` and that of `RΦ_{η̄}(K')` at `x₂`
  vanish outside degree `−1`.
- `fourierFiniteVanishingCyclesReduction : FourierFiniteVanishingCyclesReductionStatement`.

## Proof of the reduction

Fix `k`, `ℓ`, `ψ`, `κ` and `a`. The strict chart map of `π` over `f₀` is proper (instance
`isProper_finiteFourierChartMap`, module `FourierFiniteCyclesGeometry`). Statement (2) for `π`
gives systems `S`, `T` on the two charts and, at `Λ`, a natural proper exchange `t`. Statement
(1) gives the invertibility of the trait restriction maps. `isFiniteFourierStalkComparison_of_exchange`
with statement (3) gives the conditions `IsFiniteFourierStalkComparison` for the family
`K ↦ t (B^nr)`, and `finiteFourierStalkCohomology_concentrated`, with clause 3 of these
conditions and statements (4) and (5), gives the degree statement.

## Proofs of the lemmas

`isZero_pointStalkCohomology_iff_of_isIso`. The induced map of stalk complexes
`pointComplexMap` is the image of the isomorphism under two functors, so it is an isomorphism.
Apply the homology functor.

`isZero_pointStalkCohomology_of_isZero`. `isZero_pointStalkCohomology` (module
`PointStalkVanishing`) for the strict residue ring, which is a separably closed field
(`isField_strictResidueRing`, `isSepClosed_strictResidueRing`, module `NearbyStalkInertia`). The
degree-`n` homology functor takes the zero complex `C` on the strict special fibre to a zero object
(`Functor.map_isZero`), which supplies the cohomology-sheaf vanishing hypothesis of
`isZero_pointStalkCohomology`.

`isFiniteFourierExchangeThird_of_natural`. The first law of the natural exchange at `B^nr` is the
proper exchange predicate along `traitNearbyModelMap`, which is
`IsFiniteFourierExchangeThird` after unfolding the chart aliases (compare
`isFiniteFourierExchangeThird_iff`, module `FourierFiniteCyclesExchangeThird`). A local tactic
`exact_exchange` unfolds the aliases in both propositions and closes the goal through an
auxiliary motive over the differing proofs, checked by the kernel.

`isFiniteFourierStalkComparison_of_exchange`. Clause 1 is the acyclicity hypothesis; clause 2 is
`isFiniteFourierExchangeThird_of_natural`; clause 3 is `isIso_finiteFourierStalkRestriction`
(module `FourierFiniteCyclesStalkIso`), from functoriality of `T`, the invertible trait
restriction, clause 2 and clause 1; clause 4 is `finiteFourierStalkRestriction_equivariant`
(module `FourierFiniteCyclesEquivariance`); clause 5 is `finiteFourierStalkRestriction_naturality`
(module `FourierFiniteCyclesNaturality`). The definition `IsFiniteFourierStalkComparison` is
stated with the instance `compactInternalDerivedCategory` on the derived categories, while
`finiteFourierStalkRestriction_naturality` is proved without it; the two forms of clause 5 differ
only in proofs, and `exact_mod_proofs_defeq` (module `Langlands.Tactic.KernelApplication`)
converts one into the other.

`finiteFourierStalkCohomology_concentrated`. By `isZero_pointStalkCohomology_iff_of_isIso` at the
stalk restriction, the stalk cohomology of `RΦ(B_K[1])` at `x₁` and that of `RΦ_{η̄}(K')` at `x₂`
vanish in the same degrees. If `ψ = 1`, statement (5) makes `RΦ(B_K[1])` zero, so both vanish in
every degree (`isZero_pointStalkCohomology_of_isZero`). If `ψ ≠ 1`, the transform `K'` is
perverse (`isCurvePerverse_boundedConstructibleArithmeticFourier`, module
`FourierLissityReduction`), and statement (4) applied to `K'` gives vanishing outside degree `−1`
at `x₂`, hence also at `x₁`.
