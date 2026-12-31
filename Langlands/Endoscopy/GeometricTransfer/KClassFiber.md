# Common-row transfer at a prescribed real K-space class

This module connects the matching equations for real K-spaces with localization
at a stable semisimple class in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.1.11, I.2.3–8, I.4.4, I.4.7, I.5.2 and I.5.7.
For a semisimple representative $s$, the source consists of semisimple
$t$ satisfying `K.Stable s t`, including the corrected Galois condition
(st1) after transport. The constructions allow arbitrary $s$ and always
take the semisimple part of its stable class. `KDiagram.StableFibers`
specializes the source parameter of `KDiagram.Fibers` to
`KOrbital.stableSemisimpleClass K s`. Its geometric default
`KOrbital.stableClass K s` only tests conjugacy over the algebraic closure.

`KDiagram.RawMatches` assumes agreement of the determinant roots, existence of
matching tests separately for each component and elliptic datum, continuity of
stable orbital values in the regular variable, and density of the rows common
to all components for each datum. `RawMatches.transfer` constructs the continuous
linear maps on quotients by `KContinuousTransfer`. `RawMatches.isTransfer`
proves the common-row equations.

`KOrbital.RowFiber` uses the norm of the very same row data in a semisimple
parameter chart. `Fibers.ClassCharts` asks for these charts over the part of
the source class in each component, with a common prescribed target set per
elliptic datum. The source parameter need not occur on every component.
In every component meeting the class, `Fibers.source_iff` uses
`KOrbital.part_stableSemisimpleClass` to identify the source parameter condition
on semisimple points with `MW.StableInChart` relative to any member there.
On the target, each chart assumes that equality of parameters classifies
semisimple points up to `MW.StableInChart`. `Fibers.finite_classes` uses
the chart for the component of $s$ and `ArchClassFiber` to express the
target set as a finite union of stable semisimple classes. This includes
the empty set.

For `RawMatches.matching`, the restriction to each summand satisfies even
the rows peculiar to that summand by `continuousTransferOfRaw_inject`.
Each component row set contains the dense common row set. `supportOfFiber`
takes the singleton source parameter and the image of the target set as its
two finite parameter sets. These give the `Fibers.Matching` data used by
`KLocal` for geometric transfer. The construction assumes the parameter
charts and the coefficient systems in `Fibers`.
