# Laumon's Lemme (2.4.2.1): proof

Module `Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof`. The theorem
`localFourierChartComparison_proof` proves `LocalFourierChartComparisonStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierComparison`) in universe `u`: Laumon's comparison of
the local Fourier transforms with the vanishing cycles of the global Fourier kernels, Lemme
(2.4.2.1), printed p. 162, on each of the three pointed charts.

For every finite field `k`, prime `ℓ ≠ char k`, additive character `ψ` and phase `φ`, the map of
charts is weakly étale. There are compatible systems on the global and the local chart, a natural
identification of the kernels and, for every input `K`, an exchange of vanishing-cycles triangles
with invertible third component. For every representative of a lisse `V` and some shift comparison
of the local vanishing cycles, the induced comparison is an isomorphism intertwining the
arithmetic actions on the strict special fibre.

## Proof

The proof is the application of two theorems of the Library:

- `localFourierChartComparison_of_shift` (module
  `Langlands.Correspondence.Laumon.LocalFourierChartComparisonReduction`) derives the statement
  from `ChartVanishingShiftStatement`. It takes the systems `chartVanishingSystem` of the global
  and local charts, transported from the functorial specialization cones, the kernel
  identification `localFourierKernelIdentification`, and the weakly étale exchange of the chosen
  vanishing-cycles triangles (third component `chartVanishingMapExchange`). It proves the
  invertibility and the equivariance of the comparison by pasting the exchange square, the
  naturality square of the action and the shift square; the module's page describes the proof.
- `chartVanishingShift` (module `Langlands.Correspondence.Laumon.ChartVanishingShiftProof`)
  proves `ChartVanishingShiftStatement`: for every even `n` there is a shift comparison of the
  chosen vanishing cycles of a strict chart satisfying `IsChartVanishingShift` and compatible with
  the arithmetic actions. The reduction uses it with `n = 2`.

## Source

Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), (2.4.1)–(2.4.2) and Lemme (2.4.2.1), printed p. 162.
