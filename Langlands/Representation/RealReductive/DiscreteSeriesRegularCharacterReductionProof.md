# Proof of the reduction of the discrete series regular character to Harish-Chandra's regularity theorem

The module `Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof`
proves `Langlands.RealReductive.DiscreteSeriesRegularCharacterReductionStatement`
as the theorem `Langlands.RealReductive.discreteSeriesRegularCharacterReduction`:
for every linear real reductive group `R : RealReductiveGroup 𝔸 G` with a Borel
measurable structure on `⁰G`, Harish-Chandra's regularity theorem
`Langlands.Archimedean.HarishChandraRegularCharacterStatement` implies
`DiscreteSeriesRegularCharacterStatement R`. The proof applies the regularity
theorem to the group `⁰G`; the module does not prove the regularity theorem itself.

## Continuity of the split character

`Langlands.RealReductive.continuous_splitCharacter_of_action`: if the split
component `A_G` acts on a nonzero Hilbert representation `π` by the scalars
`(χ a)⁻¹`, then `a ↦ χ a` is continuous. For a fixed nonzero vector `x`, the
function `a ↦ ⟪x, π(a) x⟫ = (χ a)⁻¹ ⟪x, x⟫` is continuous, because the action
of `π` is jointly continuous. Dividing by `⟪x, x⟫ ≠ 0` and taking inverses gives
the claim.

## An irreducible unitary restriction

`exists_regularCharacter_of_isIrreducible_isUnitary_restrict` takes a group `R`
of inner type, a Haar measure `μ` on `⁰G`, and a Hilbert representation `π`
whose restriction to `⁰G` is irreducible and unitary. Write
`S = R.zeroReductive hR` for the real reductive structure on `⁰G`.

1. **`⁰G` as a Lie group.** `⁰G` carries the exponential charts
   `S.expChartedSpace` modelled on `S.lieAlgebra`, and is a smooth Lie group by
   `S.lieGroup`. It is Hausdorff and second countable, since the complex matrix
   realization `S.complexMatrixRealization` is a topological embedding
   (`S.isEmbedding_complexMatrixRealization`).
2. **The representation of `⁰G`.** The hypothesis that the restriction is
   irreducible and unitary implies admissibility for the maximal compact subgroup
   `S.maximalCompact` by `RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`.
   These data form an `IrreducibleUnitaryHilbertRepresentation` of `⁰G` with
   respect to `S.maximalCompact`.
3. **Test functions.** `restrict_mem_testFunction` gives smoothness of the
   restriction of `f ∈ TestFunction R χ` to `⁰G`. The restricted function
   has compact support by the definition of `TestFunction`.
4. **Applying the regularity theorem.** The hypothesis is applied to the model
   `S.lieAlgebra`, the group `⁰G`, the Harish-Chandra class property
   `S.isHarishChandraClass` (module
   `Langlands.Representation.RealReductive.RealReductiveHarishChandraClass`), the
   compact subgroup `S.maximalCompact`, which is compact
   (`S.isCompact_maximalCompact`) and maximal (`S.isMaximalCompact`), the Haar
   measure `μ` and the representation of step 2. It gives a function
   `Θ : ⁰G → ℂ` continuous on the Harish-Chandra regular set, covariant under
   the centre of `⁰G`, and representing the traces of the integrated operators of
   smooth compactly supported functions.
5. **The regular character.** The three clauses of `IsRegularCharacterFunction`
   follow.
   - Continuity on `{g ∈ ⁰G | R.IsRegular g}`: an element of `⁰G` regular for the
     Weyl discriminant of `R` is regular for that of `S`
     (`RealReductiveGroup.isRegular_zeroReductive_iff`, module
     `Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant`), hence
     regular in the sense of Harish-Chandra
     (`RealReductiveGroup.isHarishChandraRegular_of_isRegular`).
   - Integrability of `f Θ` for `f` in `TestFunction R χ` is the integrability
     clause of the regularity theorem for the restriction of `f` (step 4).
   - The trace identity: the operator witnessing `HasTraceOn` is the integrated
     operator of the restricted test function in the representation of step 2. It
     is trace class with trace `∫ f Θ dμ` by the regularity theorem. Its value at
     a vector `x` is the Bochner integral of `g ↦ f(g) π(g) x` over `⁰G`; this
     function is integrable because it is continuous with compact support.

## Application to a discrete series

The restriction of a discrete series to `⁰G` is unitary by the definition
of `IsDiscreteSeries`. Because the split component acts by scalars,
`isIrreducible_iff_restrict` shows that the restriction is irreducible.
An element of the centre of `G` in `⁰G` is central in `⁰G`. The regularity
theorem gives `Θ(zg) = ω(z) Θ(g)` because `z` acts by the scalar `ω(z)`.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples* (1986), Theorem 10.36, printed p. 372: the regularity theorem for
  invariant eigendistributions, of which the hypothesis
  `HarishChandraRegularCharacterStatement` is the form for characters of
  irreducible unitary representations.
  `knapp-1986-representation-theory-semisimple-groups`, SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- N. R. Wallach, *Real Reductive Groups I* (1988), §2.2.2, printed p. 48: the
  group `⁰G` and its real reductive structure, to which the theorem is applied.
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
