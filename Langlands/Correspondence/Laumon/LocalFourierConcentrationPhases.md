# The global facts behind the concentration of the local Fourier transforms

The module `Langlands.Correspondence.Laumon.LocalFourierConcentrationPhases` proves, for each
phase `φ`, the facts about the global vanishing cycles
`Φ_glob = localFourierGlobalVanishingCycles ℓ ψ φ K` that `isLocalFourierConcentrated_of_globalStalk`
(module `Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison`) needs, from the
finite chart calculation, the stationary phase at infinity and the continuity of vanishing stalks.
These are the global steps of Laumon (1987), Proposition (2.4.2.2), printed p. 163, with the finite
chart calculation (2.3.2.1), printed pp. 159–160, and the stationary phase (2.3.3.1), printed
p. 161. The global chart of the phases `(0,∞')` and `(∞,∞')` is the chart at `∞'` of `D × D' ⟶ D'`;
that of `(∞,0')` is the chart at `0'` of `D × A' ⟶ A'`. The module supports
`LocalFourierConcentrationReductionProof`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

Points (section `Points`, for a field `k`):

- `rationalStrictChartPoint_comp_infiniteFourierChartSpecialMap`: the lift of a rational point of
  the chart at `∞'` lies over the special point `finiteFourierTargetPoint k` of the strict target.
- `endClosedPoint_apply`: the point of `endClosedPoint k` is the closed point of `endRing k`.
- `localFourierGlobalPoint_comp_sourceLine`: the image of the closed pair in the global chart maps
  to the source projective line through `endClosedPoint k ≫ endTraitToProjectiveLine k φ.sourceEnd`.
- `endProjectivePoint_infinity_notMem_affineChart`: the point at infinity is not in the affine
  chart of `ℙ¹_k`.
- `comp_comp_comp_eq_comp_comp_of_eq`, `apply_comp_eq_of_comp_eq`, `disjoint_range_of_comp_eq`:
  three statements about morphisms of schemes. The first composes an equation
  `x ≫ i ≫ p = r ≫ y` with a further morphism. The second is the pointwise form of an equation of
  composites. The third says that `j` and `g` have disjoint images when, after `π`, `j` factors
  through an open immersion `a` whose image avoids `π ∘ g`.
- `localFourierGlobalStrictPoint_comp_sourceLine`: the image of the closed pair in the strict
  special fibre of the global chart, mapped to the source projective line, is
  `Spec(strictResidueBaseHom) ≫ endClosedPoint k ≫ endTraitToProjectiveLine k φ.sourceEnd`.
- `localFourierGlobalStrictPoint_infinityZero_sourceLine`: for `(∞,0')` its source coordinate is
  the point at infinity `endProjectivePoint k .infinity`.
- `fourierProjectionCompactification_i_comp_sourceLine`: the open immersion `A × A' ⟶ D × A'` of
  `fourierProjectionCompactification k` maps to the source projective line through its affine
  chart.
- `disjoint_range_fourierProjectionCompactification_localFourierGlobalStrictPoint`: the image of the
  closed pair of `(∞,0')` in `D × A'` misses `A × A'`.

Global facts (section `Global`, for `ψ` and a phase `φ`):

- `boundedConstructible_localFourierGlobalKernel`: the global kernel
  `(localFourierGlobalKernelFunctor ℓ ψ φ).obj K` is bounded constructible.
- `boundedConstructible_localFourierGlobalStalk`: the stalk of `Φ_glob` at the image of the closed
  pair is bounded constructible.
- `isContinuousFiniteModelStalk_localFourierGlobalStalk hA φ Sg hSg K hB`: from
  `AdicNearbyVanishingStalkStatement` (module `Langlands.Correspondence.Laumon.NearbyCycleContinuity`),
  the degree `−1` stalk of `Φ_glob` with the action of a compatible system `Sg` on the global chart
  is a continuous representation with a finite model, when the stalk `hB` of the special
  restriction of the global kernel at the image of the closed pair vanishes.
- `isZero_localFourierGlobalKernel_specialStalk`: that stalk vanishes for every phase.
- `isZero_localFourierGlobalVanishingCycles_puncturedSpecial φ K hInf hFin`: the pullback of
  `Φ_glob` along the punctured special fibre followed by `localFourierGlobalSpecialMap k φ` is zero.
  Here `hInf` is the vanishing of the vanishing cycles of the chart at `∞'` on `𝔾_m × s̄'`
  (`infiniteFourierLisseSpecialOpen k (gmOpen k)`), and `hFin` is the vanishing of those of the
  chart at `0'` on `A × s̄'` (`finiteFourierAffineSpecialOpen k 0`).
- `isZero_localFourierGlobalStalkCohomology φ K hInf hFin`: the stalk cohomology of `Φ_glob` at the
  image of the closed pair vanishes outside degree `−1`, given that of the chart at `∞'` at every
  point over `finiteFourierTargetPoint k` (`hInf`) and that of the chart at `0'` at
  `finiteFourierInfinityStrictPoint k 0` (`hFin`).

## Proofs

**Bounded constructibility.** The global kernel is the pullback along the first projection of the
shift by `1` of the bounded constructible complex `extendedFourierKernel` (phases with target `∞'`)
or `fourierKernelZeroExtension` (phase `(∞,0')`). Shifts and derived pullbacks preserve bounded
constructibility (`le_shift`, `boundedConstructible_leftDerivedUpperStar_obj_of_scheme`). The
vanishing cycles of a strict chart whose structure map is locally of finite type and
quasi-compact preserve bounded constructibility
(`boundedConstructible_chartVanishingCycles_padicAlgCl`, module
`Langlands.Correspondence.Laumon.ConstantFamilyFiniteSupport`). The structure map is proper, since
the projections `D × B ⟶ B` are (the instance for `fourierTraitProjection`, module
`Langlands.Correspondence.Laumon.FourierTraitRestriction`).

**Continuity.** The global chart is proper, so `AdicNearbyVanishingStalkStatement` applies to it.
It gives a compatible system `S'` such that the degree `−1` stalk cohomology of the vanishing
cycles of the bounded constructible global kernel, with the action of `S'`, is a continuous
representation with a finite model. By `rationalPointStalkAction_eq_of_isVanishingCyclesAction`
(module `Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness`) and `hB`, the actions
of `S'` and `Sg` on this stalk agree. The statement in the Library's form is reached from this one
with `congr_memo` (module `Langlands.Tactic.CongrMemo`).

**The special stalk of the global kernel.** For the phases with target `∞'` the special restriction
of the kernel vanishes everywhere (`isZero_infiniteFourierChartKernel_special`, module
`Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction`). For `(∞,0')` the kernel is the
pullback of the shift of an extension by zero from `A × A'`. The composite of the image of the
closed pair with the special immersion, the strict-chart projection and the first projection to
`D × A'` lies over `∞ ∈ D` by `localFourierGlobalStrictPoint_infinityZero_sourceLine`, so its image
misses `A × A'`. The stalk then vanishes by
`Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek`, through the
composition isomorphisms of derived pullbacks.

**Support.** By `localFourierPuncturedSpecial_comp_sourceLine'` (module
`Langlands.Correspondence.Laumon.LocalFourierSpecialFibre`) the image of the punctured special fibre
in the special fibre of the global chart maps into `𝔾_m` in the source projective line; for the
phases with target `∞'` the open of the special fibre over `𝔾_m` is
`infiniteFourierLisseSpecialOpen k (gmOpen k)`. For `(∞,0')` the image factors through `A × A'`
(`exists_localFourierPuncturedSpecial_comp_finiteAffine`), and the open of the special fibre over
`A × A'` is `finiteFourierAffineSpecialOpen k 0`. In both cases
`isZero_leftDerivedUpperStar_of_comp_eq` concludes.

**Degrees.** For the phases with target `∞'` the global vanishing cycles are those of the chart at
`∞'`, and the image of the closed pair lies over `finiteFourierTargetPoint k`
(`rationalStrictChartPoint_comp_infiniteFourierChartSpecialMap`). For `(∞,0')` they are those of
the chart at `0'` with `κ = k` and `a = 0`, and the image of the closed pair is
`finiteFourierInfinityStrictPoint k 0` (`localFourierGlobalStrictPoint_infinityZero`, module
`Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkComparison`).

**The pointwise geometry.** Rewriting with point evaluations directly in the concrete composites
of chart morphisms fails, because their intermediate objects are written in different but
definitionally equal forms. The three general statements about schemes are therefore proved with
variable schemes and applied to the concrete morphisms.
