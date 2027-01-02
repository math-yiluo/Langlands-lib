# Simultaneous transfer from rational transporters and reverse branches

Work with the family carrying the actions specified by `Transitions`.
The theorem `TransportPatches.nonarchimedean_iff` reduces the full
nonarchimedean assertion, including the cuspidal image, to solvability of
local indicators at singular sources in the ambient elliptic coordinates.
It assumes `TransportPatches`, slice variation at those elliptic coordinates
and slice variation on the pair coordinates over each proper representative.

## Local data

`ReverseBranches` consists of a class chart on a locally compact Hausdorff
zero-dimensional space, coherence, compatibility, cycle tests and branch
patches. The cycle tests supply regular blocks by character separation,
giving elliptic inversion. The branch patches provide germs for cuspidal
target tuples by regular interpolation or descent. The chart gives cutoff
and support control for local comparison. These arguments do not use
forward matching of arbitrary source tests.

`TransportPatches` uses these data on the ambient family and on one
family for each proper representative. It includes source and target tower
charts, source patches over the closures of elliptic images, and
`EllipticTransport` at each representative. The ambient and proper chart
spaces may lie in different universes.

## Proof and range

The tower charts supply geometric leading terms by semisimple descent.
The extension patches give the required germs of prescribed source
orbital values. Each proper transport gives the Weyl cosets, source and
target identifications and, by the normalizer change of variables, the
equivalence of individual solution equations. Together these data give the
hypotheses of `CosetCriterion` with the row laws from `normDensity`.

The same construction separates the two directions of the image result.

* On the domain of elliptic solutions, projection to the elliptic classes
  is injective under slice variation over the proper representatives.
  This uses generic detection and ambient inversion.
* Assuming ambient elliptic existence, lift the source graded pieces using
  the source germs. Generic proper lifting and the ambient local comparison
  prove surjectivity onto the simultaneous family. This argument needs no
  proper slice variation. With slice variation at **all** proper pairs,
  `GenericFamilies` now gives the exact test-function range, with one
  parabolic test per source Levi.
* Combining the two directions gives `equiv` on the entire orbital
  quotient. `top_solves` gives its elliptic matching equations. For a
  proper coordinate with slice variation, `constant_solves` gives every
  row of its matching equation for the source constant term.

This is a conditional derivation of the graded comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.4, pp. 62–63, I.4.2, p. 76 and I.4.11(i)–I.4.12, pp. 95–97.
The geometric transport, charts, patches, cycles, variation and singular
indicator inputs are separate questions for a given family.
