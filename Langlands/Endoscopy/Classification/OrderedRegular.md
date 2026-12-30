# Mixed regular rows of an ordered transfer

`PacketTable.Transfers.OrderedRegularStatement` is an internal criterion
for two geometric inputs to the ordered comparison. It combines the
auxiliary regular locus of `SimultaneousTransfer` with the generation
criterion in `LocalReferenceImage`.

Fix ordered cuts \(Y\) at a representative \(s\) and a `GroupChart` \(C\)
for a local matching over a nonarchimedean local field of characteristic
zero. Write \(g_{ij}(t)\) for the product of the positive orbital value
at row \(i\) and the negative orbital value at row \(j\) of the ordered
pair \(t\). Require, for each \(i,j\), an auxiliary regular point \(p\)
and a complex scalar \(c\) with
\[
  g_{ij}(t)=c\,\mathrm{SO}_{p}(C.\mathrm{target}(t))
\]
for every pair. Here \(\mathrm{SO}\) is the normalized stable evaluation
in `V.tests`. The point and scalar can depend on the two indices.
The point need not belong to the smaller set of matching rows.

The first conclusion is `Y.DenseRows`. Each mixed evaluation belongs
to the pointwise closure on pure tests of the scalar multiples of
diagonal evaluations. This uses stable local constancy and density of
the matching rows in the auxiliary regular set.

The second conclusion is `Y.GridSpan` given any `ReferenceChart` \(R\)
for the same \(D,x,s\) satisfying `R.Generated`. That hypothesis concerns
generation of the projected simultaneous image by the product classes
in it. Through `ReferenceChart.generates` it gives a span of supported
source tests admitting matching pairs. The diagonal values of those
pairs determine the mixed values by the first conclusion. The charts
can use different regular indices because they refer to the same
matching relation on supported tests.

The criterion neither constructs the mixed points nor asserts generation
for an arbitrary projection. The latter is an extra input to the image
description in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.4.11(i), pp. 95–96.
