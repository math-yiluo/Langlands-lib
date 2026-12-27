# Proof of the finite cover of the moving quotient

`Langlands.Endoscopy.Weighted.Unramified.raoCover` proves
[`RaoCoverStatement`](RaoCover.md), the finite cover of the moving quotient
from unipotent and height data used in the local deformation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195, at all universe levels of the statement.

The module applies the reduction `RaoCover.raoCover_of` of
[`RaoCoverReduction`](RaoCoverReduction.md) to the following thirteen proved statements.

- `gradedWalls` ([`GradedWallsProof`](GradedWallsProof.md)) proves
  [`GradedWallsStatement`](GradedWalls.md).
- `raoChambers` ([`RaoChambersProof`](RaoChambersProof.md)) proves
  [`RaoChambersStatement`](RaoChambers.md).
- `raoHeights` ([`RaoHeightsProof`](RaoHeightsProof.md)) proves
  [`RaoHeightsStatement`](RaoHeights.md).
- `raoInverse` ([`RaoInverseProof`](RaoInverseProof.md)) proves
  [`RaoInverseStatement`](RaoInverse.md).
- `raoRadical` ([`RaoRadicalProof`](RaoRadicalProof.md)) proves
  [`RaoRadicalStatement`](RaoRadical.md).
- `raoLeviStatement` ([`RaoLeviProof`](RaoLeviProof.md)) proves
  [`RaoLeviStatement`](RaoLevi.md).
- `raoDomain_openDensity` ([`RaoDomainProof`](RaoDomainProof.md)) proves
  [`RaoDomainStatement`](RaoDomain.md).
- `raoRealization` ([`RaoRealizationProof`](RaoRealizationProof.md)) proves
  [`RaoRealizationStatement`](RaoRealization.md).
- `raoPresentation` ([`RaoPresentationProof`](RaoPresentationProof.md))
  proves [`RaoPresentationStatement`](RaoPresentation.md).
- `raoTerminal` ([`RaoTerminalProof`](RaoTerminalProof.md)) proves
  [`RaoTerminalStatement`](RaoTerminal.md).
- `densityComponents` ([`DensityComponentsProof`](DensityComponentsProof.md))
  proves [`DensityComponentsStatement`](DensityComponents.md).
- `densityChart` ([`DensityChartProof`](DensityChartProof.md)) proves
  [`DensityChartStatement`](DensityChart.md).
- `densityGallery` ([`DensityGalleryProof`](DensityGalleryProof.md)) proves
  [`DensityGalleryStatement`](DensityGallery.md).

The statements about density data with a compact parameter enter in the
universe `max u w` of the ambient and Levi groups. How the thirteen
statements combine is described on the page of the reduction.
