# Concentration of a local Fourier transform from the global stalk

The module `Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison` proves the
deduction at the heart of Laumon (1987), Proposition (2.4.2.2), printed p. 163: an invertible
equivariant comparison of the global vanishing cycles of a phase with the shifted local vanishing
cycles transfers support, degree and continuity properties of the global vanishing cycles at the
image of the closed pair to the three conditions of `IsLocalFourierConcentrated` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`). The module supports
`LocalFourierConcentrationReductionProof`, which supplies the hypotheses for each phase.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

- `isZero_of_isZero_shift n h`: in a preadditive category with a shift by `ℤ`, an object whose
  shift by `n` is zero is zero.
- `isLocalFourierConcentrated_of_globalStalk ℓ ψ φ S₀ Sg T K V Θ hΘ heq hW hbc hdeg hcont`: let
  `ψ` be an additive character, `φ` a phase, `K` a bounded constructible complex on `𝔸¹_k`, `V`
  a lisse sheaf on the punctured trait, `P` the local vanishing cycles
  `vanishingCycles (localFourierChart k) ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))`
  and `Φ_glob = localFourierGlobalVanishingCycles ℓ ψ φ K`. Let `Θ : L(g)^* Φ_glob ⟶ P⟦2⟧` along
  `g = localFourierGlobalSpecialMap k φ` be invertible (`hΘ`) and satisfy
  `IsLocalFourierChartEquivariant ℓ ψ φ Sg T K _ Θ` (`heq`) for a system `Sg` on the global chart
  and a local system `T`. Suppose:
  - `hW`: the pullback of `Φ_glob` along the punctured special fibre followed by `g` is zero;
  - `hbc`: the stalk of `Φ_glob` at the image `localFourierGlobalStrictPoint k φ` of the closed
    pair is bounded constructible;
  - `hdeg`: the stalk cohomology `pointStalkCohomology` of `Φ_glob` at that point vanishes in
    every degree `n ≠ −1`;
  - `hcont`: the degree `−1` stalk cohomology, with the action of `Sg`
    (`localFourierGlobalStalkAction`), is a continuous representation with a finite model.

  Then `IsLocalFourierConcentrated ℓ ψ φ S₀ V` holds for every local system `S₀`.

## Proof

**Support.** The pullback of `P⟦2⟧` to the punctured special fibre is the pullback of
`L(g)^* Φ_glob` through `Θ`, which is the pullback of `Φ_glob` along the composite
(`leftDerivedUpperStarComp`), zero by `hW`. Pullback commutes with the shift (`commShiftIso`), so
the pullback of `P` is zero (`isZero_of_isZero_shift`).

**Degree one.** By `isZero_homology_of_localFourierSpecial` (module
`Langlands.Correspondence.Laumon.LocalFourierSpecialFibre`) the `n`-th cohomology sheaf of `P`
vanishes once those of its pullbacks to the punctured special fibre and to the closed pair do. The
first is zero by the support. For the second, with `n ≠ 1`, the stalk map
`stalkComparisonMap` (module `Langlands.Correspondence.Laumon.LocalFourierStalkComparison`) is an
isomorphism of the stalk of `Φ_glob` at the image of the closed pair with the shift by `2` of the
stalk of `P`. Its cohomology in degree `n − 2 ≠ −1` vanishes by
`isZero_homology_leftDerivedUpperStar_of_isZero_pointStalkCohomology` (module
`Langlands.Correspondence.Laumon.PointStalkDetection`), applied to the separably closed residue
field `strictResidueRing k` (`isField_strictResidueRing`, `isSepClosed_strictResidueRing`) with
`hbc` and `hdeg`. The shift isomorphism of the cohomology functors carries degree `n − 2` of the
shift to degree `n`.

**Continuity.** `localFourierStalkComparisonIso` identifies the degree `−1` global stalk with the
degree-one stalk `localFourierStalk` of `P`, and by `localFourierStalkComparisonIso_comm` it
intertwines the action of `Sg` with the action of `T`. The local system `T` and the given system
`S₀` induce the same action on the stalk at the closed pair
(`rationalPointStalkAction_eq_of_isVanishingCyclesAction`, module
`Langlands.Correspondence.Laumon.VanishingCyclesActionUniqueness`): both are compatible with the
vanishing-cycles triangle by the first part of `IsEquivariant`, and the stalk of the special
restriction of the local kernel at the closed pair vanishes
(`isZero_localFourierKernel_specialStalk`). So the isomorphism intertwines the action of `Sg`
with `localFourierStalkAction ℓ ψ φ S₀`, and `IsContinuousFiniteModelStalk.of_iso` (module
`Langlands.Correspondence.Laumon.PointStalkActionTransport`) carries `hcont` across. The result
of `of_iso` and the goal are stated in different but definitionally equal forms; the tactic
`congr_memo` (module `Langlands.Tactic.CongrMemo`) closes the goal with it.
