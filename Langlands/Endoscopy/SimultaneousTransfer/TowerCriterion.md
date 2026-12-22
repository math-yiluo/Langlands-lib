# Local source extension over elliptic parameters

`ChartCriterion.of_geometry` specializes the
[chart criterion](ChartCriterion.md) to the
[geometric lists of twisted Levi charts](TowerIncidence.md).
The purpose of the specialization is to locate the source extension
problem in the filtration argument of Moeglin and Waldspurger,
I.4.2, pp. 76–78 and I.4.11–12, pp. 95–101.

`LeviTowers.chartGrading` uses the common fixed Lie dimension, joint
kernels of the further constant terms, and invariants of the rational
Weyl action on the source. For a representative \(p\), `ellipticClosure`
is the closure in the ambient parameter space of the image of common
regular points elliptic in \(M_p\). `PatchesAtElliptic` asks for a
[centralizer neighborhood](SourceNeighborhood.md) or a finite family
of [regular sections](SourceSections.md) covering the rows near each
parameter in this closure. The closure allows for limits of elliptic
points at singular parameters.

`SourceCharts.patches` deduces the full local extension criterion.
On the closure, separation gives covariance of the prescribed values,
as required for the regular sections. Off the closure, the open
complement is a neighborhood where the prescription vanishes.
Indeed the prescription is zero by definition on the other indices.
On the distinguished Levi a nonzero evaluation would force the point
to be interior by `interior_of_ne` and hence elliptic by
`elliptic_of_interior`, contradicting membership in the complement.

The constructor combines these patches with source and target
incidence and applies `ChartCriterion.of_towers`. In particular it
requires semisimplicity descent, source coherence, the chart lists,
the local patches just described, and the ambient, lower and proper
transfer data of the chart criterion. The simultaneous transfer
conclusions use the row comparison as in `ChartCriterion.nonarchimedean`.
