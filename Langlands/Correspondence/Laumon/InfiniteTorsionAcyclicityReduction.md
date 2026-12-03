# Universal local acyclicity of the torsion Fourier kernel from the transport properties

The module `Langlands.Correspondence.Laumon.InfiniteTorsionAcyclicityReduction` proves the
torsion local acyclicity `Langlands.Henniart.Laumon.InfiniteFourierTorsionAcyclicity k` of
`Langlands.Correspondence.Laumon.KernelAcyclicity` for every finite field `k`, under six
hypotheses. The hypotheses are the propositions of
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`:

- `LocallyAcyclicRetractStatement`;
- `LocallyAcyclicSourceOpenImmersionStatement`;
- `LocallyAcyclicTargetOpenImmersionStatement`;
- `LocallyAcyclicFiniteDirectImageStatement`;
- `LocallyAcyclicUniversalHomeomorphismStatement`;
- `LocallyAcyclicVanishingCyclesComparisonStatement`.

This module does not prove them. All declarations are in the namespace
`Langlands.AlgebraicGeometry`.

## Main results

| Declaration | Statement |
| --- | --- |
| `isLocallyAcyclicAtRelative_pullback_of_chart` | reduction of local acyclicity of a base change `𝔸¹_D ×_D Y ⟶ Y` to the charts of `D` |
| `affineChartMap_eq` | over the affine chart, `𝔸¹_{Y₀} ⟶ 𝔸¹_{ℙ¹_k}` factors through `A × A'` by `(x, w)` |
| `isLocallyAcyclicRelative_affineChart` | over the affine chart, the projection is locally acyclic relative to the pullback of the kernel |
| `infiniteFourierTorsionAcyclicity_of_transport` | the six hypotheses imply `InfiniteFourierTorsionAcyclicity k` |

## Proofs, as implemented

**Reduction to a chart.** Let `C : U ⟶ D` be an open immersion, `g : Y ⟶ D`, and `x` a geometric
point of `P = 𝔸¹_D ×_D Y` whose image in `D` lies in the image of `C`. Let `Y' = g⁻¹(C)`, with
`g' : Y' ⟶ U` the lift of `g`. The morphism `ε : 𝔸¹_{Y'} ⟶ P` has components `𝔸¹_{Y' ⟶ D}` and the
projection to `Y' ⊆ Y`. It is the base change of the open immersion `Y' ⟶ Y`
(`IsPullback.of_right` with `AffineSpace.isPullback_map`), hence an open immersion. The point
`x` lifts through `ε`. The source open immersion hypothesis for `ε` and the target open
immersion hypothesis for `Y' ⟶ Y` reduce the question to `𝔸¹_{Y'} ⟶ Y'`. There the sheaf is the
pullback along `𝔸¹_{g' ≫ C}`, up to the composition isomorphism and the retract hypothesis.

**The affine chart.** `𝔸¹_{w ≫ affineChart}` is `(x, w)` followed by the open immersion of the
plane (`affineChartMap_eq`). So the pullback of the kernel is the pullback of the Artin–Schreier
sheaf of `x y` along `(x, w)` (`upperStarLowerShriekIsoOfFactor`). That sheaf is locally constant,
and `𝔸¹_{Y₀} ⟶ Y₀` is smooth, so `isLocallyAcyclicRelative_forgetSheaf_of_smooth` applies.

**The chart at infinity.** The pullback of the kernel is `j_! ℒ_ψ(x / z)`
(`nonempty_iso_upperStar_infiniteFourierTorsionKernel`). It is locally acyclic by
`isLocallyAcyclicRelative_infinityKernelSheaf`. That theorem needs a character with `ψ(a) - 1` a
unit, which `InfiniteFourierTorsionAcyclicity` assumes.

**Assembly.** The two charts cover `ℙ¹_k`
(`ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart`). Every geometric point of
`P` lies over one of them, and the chart reduction applies.

## Source

N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes exponentielles*, Publ.
Math. IHÉS 62 (1985), Théorème (2.4.4), printed pp. 159–160, gives universal strong local
acyclicity relative to the extended Artin–Schreier kernel for the projection to the dual
projective line. The formalized comparison is relative to the underlying abelian sheaf
after every base change. It uses Lemme (2.4.2) and the factorization through a radicial
surjection and a smooth morphism from the proof of Théorème (2.4.1), printed pp. 158–159.
