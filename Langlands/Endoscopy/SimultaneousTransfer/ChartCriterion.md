# Simultaneous transfer from local charts

`LocalFamily.ChartCriterion.nonarchimedean` gives a sufficient criterion for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11 (i), pp. 95–96. The criterion follows the separation of the Levi and
elliptic arguments in I.4.12, pp. 97–101. It applies to a [local family](LocalDiagram.md)
over a nonarchimedean local field of characteristic zero. All quotients and
maps use the fixed Haar coordinates in that family.

## Inputs

* `RowLaws.of_density` builds the row laws from density of the strong,
  common and ambient rows. It combines [local constancy of stable
  orbital integrals](StableLocal.md), [stable class restriction](StableClassRestriction.md),
  [separation](StableSeparation.md) and [transition density](TransitionDensity.md)
  with [Levi class descent](LeviClassDescent.md) and
  [centralizer equality](LeviCentralizer.md) via the two constructors in
  [LocalDiagram](LocalDiagram.md). Assume the local row comparison statement.
  Require the compatibility of the factors, symmetries and
  irrelevant pairs specified in `LocalFamily.Compatible`.
* On the ambient family use a locally compact Hausdorff zero-dimensional
  parameter space. Require [forward charts](ForwardDescent.md) over every
  parameter for each elliptic coordinate. Cover the essential regular points
  by [character rows](CharacterRows.md). For the reverse direction give the
  [orbital descent data](OrbitalDescent.md) on the locus, including the
  Fourier identities, extension, regular sections and visibility conditions.
  Here the individual transfer used in descent comes from the forward charts.
* Each proper occurrence needs its own forward charts. On each representative
  Levi give a family with coherent source measures, the same elliptic chart
  conditions and the action relating its coordinates to the corresponding
  proper fiber. On the ambient grading impose [source geometry](LocalGrading.md),
  [source patches](SourceSections.md) and [target geometry](TargetGrading.md).
  `SourcePatches` allows a choice at each parameter for each representative.
  The prescriptions may vanish locally, admit [centralizer descent](SourceNeighborhood.md),
  or satisfy the ambient character law and admit regular sections.
* For the grading by proper restriction kernels and Weyl invariants,
  `ChartCriterion.of_towers` derives the two geometry conditions from
  incidence and action data for [nested Levi subgroups](LeviTowers.md).
  With coherent ambient measures, `LeviTowers.withWeyl` uses the finite
  [rational Weyl actions](WeylAction.md). For this grading,
  `LeviTowers.covariant` derives the character law for regular sections
  from [separation of interior rows](TowerOverlap.md). This requires that
  conjugations back into the same Levi normalize it and that no interior
  row be conjugate to a row prescribed zero on another Levi.

These hypotheses include analytic and geometric existence assertions for the
charts. The criterion does not construct them for arbitrary endoscopic data.

## Argument

Local matching and clopen patching yield the elliptic and lower transfers.
`EllipticCharts.toData` applies finite character separation and orbital descent,
using the matching sum and properness of semisimple orbits together with
the [orbital interpolation theorem](OrbitalInterpolation.md).
The resulting data give [inversion and local comparison](AnalyticReduction.md)
on the ambient family and on the representatives. `properPieces` obtains
proper detection and lifting from the latter. The local source patches give
the source grading. Target geometry gives the leading term condition.

The row comparisons extend each matching map to all pair coordinates by
`comparisonFromRows`. Thus `nonarchimedeanReduction` gives injectivity,
projected range and cuspidal image. Uniqueness identifies the transfer with
the constructed product of individual transfers. Finally `equiv` uses
[the extended equivalence](SimultaneousEquiv.md) to reconstruct a unique source
class from a simultaneous family. Projection gives the elliptic transfer, and
`inverse_levi` computes each proper coordinate by transferring the constant
term of that source class. The reconstructed class is cuspidal precisely
when all proper components of the family are zero.
