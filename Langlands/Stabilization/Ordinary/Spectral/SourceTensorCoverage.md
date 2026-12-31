# Enlarging the level before imposing local restrictions

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
proof of Corollary 5.2, pp. 71–73, uses an auxiliary finite place in
removing local restrictions. This module gives a sufficient condition
for the corresponding product span to contain a finite family of
projected tests after enlargement.

`SourceProducts.TensorLevels D Lv E` assumes compatibility of the
archimedean data with the discrete system `D`, and integral levels and
good local tests outside the finite set `E`. `of_transfer` extracts the
last two conditions from transfer data. `cofinal` takes the union of
`E` with the initial set of places to get compatible levels on every
component, then uses `RealizedLevels.Discrete.cofinal` to refine the
initial level past any prescribed finite set.

`coverage` chooses one set $V$ containing both $E$ and the original
places. For each test in the family take the threshold for its adelic
extension from `RealizedLevels.Discrete.threshold`. Take $V$ to be the
places of a common compatible refinement containing all the thresholds.
There the extensions are realized by transfer tensors. On any further
compatible level refining the original one and containing $V$, transition
by the unit factors preserves each adelic realization by
`RealizedLevels.Discrete.adelic_transition`. Thus
`TensorMaps.Covers.enlarge_mem` gives membership in the product span for
any system of local maps surjective at finite places of $V$ and lifting
the unit at every added place.

`with_auxiliary` selects a finite place from an arbitrary infinite set
outside this $V$, then constructs a compatible refinement including it.
In particular the unit condition applies there. These assertions do not
construct local maps or give spectral vanishing on restricted products.
