# Discrete coefficients from comparisons on restricted tests

Arthur, *A stable trace formula III*, §§4–5 and §9, pp. 128–132, separates infinitesimal characters, removes restrictions on the tests, and uses (9.1) and (9.2) to compare discrete coefficients. The coefficient formulas are in *A stable trace formula I*, §§5 and 7, particularly (7.9)–(7.11). This module combines conditional versions of those steps for a diagram of projected discrete distributions.

## Inputs

`Characters.Covers` requires `AuxiliaryCovers` on the lower groups. At each quasisplit site, nonnegative radius and label it also requires geometric levels whose unstable spaces separate the complementary character coordinates, with `StableCover` at each of those levels. `DifferenceAbove` requires `DifferenceCover` for a nonquasisplit source at every refinement containing a fixed finite set of places. The two covers use the spanning, local spectral and restricted multiplier hypotheses of `LevelElimination`. The stable cover also includes regular kernel and row extension conditions.

The character arguments use `Characters.Compatible`, including the kernel conditions for transfer of individual stable characters and the inverse change of coordinates on ordinary support. The existence and identification of the character families, geometric models, radii, transfer maps and covers for Arthur's groups are separate mathematical inputs.

## Deductions

* `Covers.compared` obtains the lower kernel hypotheses by rank induction through `AuxiliaryCovers.step.nullThrough`. Applying `StableCover.vanishes` gives the stable comparison on the separating levels. The induction of `CoefficientInduction` now yields `supported`, and `principal` identifies the unique solution of the principal coefficient equations. `stable_sum` expands the inductively defined stable distribution using just the stable coordinates at each label.
* `difference` is automatic at a quasisplit site. Elsewhere it applies `DifferenceCover.zero` on the specified sphere and uses the radius support of the residual slice off that sphere. Summation and descent from the cofinal refinements give `distribution`, equality of the endoscopic and ordinary distributions. This part does not need character compatibility.
* `cancellation` applies `Lower.assembled_eq_iff` to the individual slice equalities. Thus even the extra coordinates in the enlarged family have determined coefficients, zero outside the embedded ordinary support. `assembled_sum` expands the ordinary distribution in the assembled coefficients. Both sum theorems assert `HasSum` over labels of the sums within each label. They make no exchange of infinite summations.
