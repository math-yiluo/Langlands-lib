# Splitting the real transfer by stable semisimple class

Mœglin–Waldspurger, vol. 1, I.5.7, p. 134 prescribes a finite union of
stable semisimple classes for each endoscopic datum. This module refines
the finite sum in `KLocalSum` by partitioning each of these target supports.
The source of the diagram is fixed by `KDiagram.StableFibers` at the
semisimple class defined by `K.Stable s` with condition (st1).

`RealStable.Classes Y U` records a finite-dimensional parameter with the
smoothness, invariance and Jordan properties of `ArchStablePartition`.
Its finite index set is the image of the prescribed semisimple set $U$.
On semisimple points it must classify `MW.StableInChart`. Hence each piece
is the stable semisimple class of some representative in $U$ (`piece_class`),
and a point belongs to $U$ exactly when it belongs to a unique piece
(`partition`). For the top entries of a real diagram `Fibers.classes`
obtains these data from `Fibers.ClassCharts`, using the chart on the
component of the source representative. The different components already
use the same target set in `ClassCharts`.

`Classes.assemble` is the stable sum isomorphism tensored with the dual
Haar line downstairs, using `measuredAssembly`. In Haar coordinates its
evaluation at any stable test is the sum of the individual evaluations.
`Classes.inject` inserts one distribution with zeros at the other indices.
Consequently its evaluation is unchanged and the sum of these insertions
is `assemble`. This includes the empty index set, where the space assembled
from the empty family is zero.

Given matching and the support hypotheses of `Fibers.Matching`,
`Fibers.classTransfer` composes insertion with the measured transfer for
one datum. `classTransfer_eval` proves the transpose formula on the
individual term by evaluation on a transferred test in Haar coordinates.
`transferGeom_classes` expands transfer of an assembled family as the double
sum over data and classes by linearity. Under injectivity of the map on
local tests, `exists_class_sum` takes a preimage under `transferGeom` and
applies the inverse assembly isomorphisms to give a representation of every
measured source distribution over the prescribed class by this double sum.
