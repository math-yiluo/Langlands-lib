# The four branches of scalar induction

`StarStepsStatement` is a conditional assembly of the induction in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §§7.2–7.6. The common local system,
the group $G$, the assigned Aubert family through its degree and the packet
hypothesis `L.PacketInput G` are fixed. The marked cases are indexed by an
arbitrary range `ok` on the table for the extension of $G$.

For each such case, `StarStepRow` supplies parabolics, a Jacquet table with
the penultimate derivative comparison, the ambient degree bound (the group
is $G$ or has strictly smaller degree), and co-temperedness of the residual
parameter. It also supplies independence of block traces, exchange of the two
special linear factors and the infinitesimal character comparisons needed by
`StarSwapStatement`. Its `lifts` field applies to a comparison giving that
row, duality, tempered key and dual representation on the prescribed group.

`StarStepLifts` explicitly assumes the almost-supercuspidal implication of
§7.3. Off that locus it requires the first derivative realization at this
occurrence, the lifts at the outputs of the two derivative operations with
the required residual parameters, and the mixed replacement data in case (c).
The two derivative lifts use the packet occurrence universe for summands.

Given the Jacquet rules and the component implications in `StarStepLemmas`,
the conclusion is existence of `StarPacketSteps` on this same range. This
reduction leaves the construction of the local comparisons and lifts, and
the verification of the initial implication, as explicit hypotheses.
