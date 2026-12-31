# Normalizing the integral volume at a selected place

`KPTraceCoverData.SelectedMassStatement` concerns a finite place of a number field containing a primitive $n$th root of unity, with $n>0$, positive rank and a chosen local component. The measure on the covering group is the Haar measure of `tracePlace`. The linear group has two measures, its sheet measure and the transport of `localHaar` by the completion chart. The latter gives the integral subgroup volume one. `completionFactor` is the scalar expressing the transported Haar measure in terms of the sheet measure, viewed in $\mathbb C$.

The theorem `selectedMass` says that the volume of the full inverse image of the integral subgroup, multiplied by `completionFactor`, equals $n$. This internal normalization identifies the finite volume used in the covering chart with the change of Haar measure in the linear trace formula.

First `KPTracePlace.fullVolume` works with any compact open subgroup $U$. Intersect $U$ with the domain of the local splitting to form $J$. On the lift of $J$ projection is injective, so `kpSheetVolume` identifies the measure of the lift with the sheet measure of $J$. By `kpMap_liftSubgroup`, the pushforward of covering Haar gives $J$ this volume multiplied by the cardinality of the roots of unity, which is $n$. Properness and openness of projection ensure the pushed measure is Haar. Applying `mass_relIndex` to both linear measures extends the computation from $J$ to $U$, without assuming a splitting on $U$.

Finally `traceLocalEquiv_right` identifies the inverse image in the chart with the one in `fullVolume`. The identity `kpTraceCompletion.integral_scale` cancels the sheet volume against the completion factor.
