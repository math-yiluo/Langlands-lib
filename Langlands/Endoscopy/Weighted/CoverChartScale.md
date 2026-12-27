# Compact volume after passage to the cover

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, transports a stabilizer measure by splitting off the connected centre. Section 5.3, p. 151, uses this construction for the comparison of maximal tori. The following index formula is a consequence of the quotient comparison with this normalization.

Fix a twist and original class charts. At a refined label write \(o\) for `originalIndex` and \(r\) for `refinedIndex`. The latter counts the distinct covering unit orbits above one original unit orbit and multiplies that count by the covering stabilizer index. `ClassChart.unitMass` assigns \(r/o\) to the label using the inverse of the refinement bijection.

Assume `NormalizedAt` for the covering measures and compact mass one on the corresponding original stabilizer. `NormalizedAt.mass` proves that \(r/o\) is positive and is exactly the Haar measure of the largest compact subgroup on the cover. The level identity and the stabilizer calculation for the transporter allow `StabilizerUnits.measure` to give \(o\,\mathrm{vol}(V)=r\). The original index is nonzero. The subgroup \(V\) contains the open intersection of the covering level with the stabilizer, so its Haar measure is positive.

`NormalizedAt.divide_unitMass` divides the stabilizer measures by these masses, giving compact volume one at every refined label. Neither equality of the two indices nor independence of the ratio across different labels is assumed.
