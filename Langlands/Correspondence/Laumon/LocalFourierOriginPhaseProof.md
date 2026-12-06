# The finite-origin phase of the local Fourier transform

The theorem `Langlands.Henniart.Laumon.localFourierOriginPhaseFromVanishingCycles` proves
`LocalFourierOriginPhaseFromVanishingCyclesStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`) in every universe `u`. Fix a finite
field `k`, a prime `ℓ ≠ char k` and a nontrivial additive character `ψ : k → ℚ̄_ℓ`. Systems of
vanishing cycles are chosen on the global chart at infinity, on the local chart and on the
identity chart of the origin trait, together with an identification of the kernels. They are
chosen once, before the input. Let `K` be a bounded constructible complex on the affine line
whose Weil realization is curve-perverse. Then `IsLocalFourierOriginPhase` holds for `K`. The
arithmetic generic cone of the specialization triangle of `K` at the origin is `V[1]` for a lisse
sheaf `V` on the punctured trait. The comparison map `d` sends degree `−1` of the stalk at the
origin of the vanishing cycles of the Fourier kernel on the chart at infinity isomorphically onto
`localFourierZeroInfinity ℓ ψ V`. It intertwines the global arithmetic action with
`localFourierZeroInfinityAction`.

## Proof

The proof is one application of `localFourierOriginPhaseReduction`, which proves
`LocalFourierOriginPhaseReductionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseInputs`). The reduction derives the
target from four premises, each proved by a theorem of the Library:

| Premise | Theorem | Module |
|---|---|---|
| `TraitSpecializationTriangleStatement` | `traitSpecializationTriangleExists` | `Langlands.Correspondence.Laumon.TraitSpecializationTriangleProof` |
| `InfiniteFourierLisseVanishingStatement` | `infiniteFourierLisseVanishing` | `Langlands.Correspondence.Laumon.InfiniteChartLisseVanishingProof` |
| `CurvePerverseOriginGenericConeStatement` | `curvePerverseOriginGenericCone` | `Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeProof` |
| `LocalFourierChartFunctorialComparisonStatement` | `localFourierChartFunctorialComparison` | `Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof` |

The premises say the following:

- the specialization triangle on the arithmetic origin trait exists, with a system of vanishing
  cycles on its identity chart;
- the vanishing cycles of the Fourier kernel on the chart at infinity vanish over the lisse locus
  of the input;
- for a curve-perverse input, the generic cone of specialization at the origin is a lisse sheaf
  placed in degree `−1`;
- Laumon's chart comparison holds for an arbitrary morphism of source complexes, not only for
  isomorphisms.

`LocalFourierOriginPhaseReduction.md` explains how the reduction combines them, following Fu,
Lemma 4.1. The kernel is applied to the specialization triangle. The closed-fibre term dies by
the lisse vanishing, and the remaining term is the local transform of `V` after the two shifts.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.3.3.1), printed p. 161.
  [Numdam](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
- L. Fu, *A Thom–Sebastiani theorem in characteristic p*, Math. Res. Lett. 21 (2014), Lemma 4.1
  and its proof, printed pp. 112–113.
  [PDF](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2014/0021/0001/MRL-2014-0021-0001-a008.pdf)
