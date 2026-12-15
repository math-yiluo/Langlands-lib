# Crystalline comparison for any regular reference

`harrisKottwitzVirtualAtPDifferences` proves `HarrisKottwitzVirtualAtPDifferencesStatement`.
The geometric residue field has characteristic $p$ by passage from the place over the rational prime. It is algebraically closed, so `VirtualDieudonne.exists_coherentSource` gives a finite realization with coherent Cartier duality. Use that duality in `withDual` throughout the comparison.

`VirtualDatum.alternatingFrame_of_coherent` gives alternation for the original polarization. The matching norm and regularity provide the initial comparison by `VirtualReference.initial`. The underlying realization is unchanged by the choice of duality, so `VirtualWitt.nonempty_frame` upgrades that comparison to a Frobenius frame. The valuation condition on the multiplier is the first clause of the cocharacter hypothesis. Applying `VirtualReference.exists_atP_change` to these data gives the required rational change.
