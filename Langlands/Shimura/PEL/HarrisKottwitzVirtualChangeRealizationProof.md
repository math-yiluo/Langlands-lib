# Proof of realization of a global virtual change

This proves `HarrisKottwitzVirtualChangeRealizationStatement`, the polarization step of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1, pp. 439–440.

Take an arbitrary family giving the prescribed matches and any global change $b$ localizing to it. Real equivalence to the neutral class allows `harrisKottwitzVirtualChangePolarization` to choose a nonzero rational factor $q$ such that the change by $q b$ is a rational polarization. Use `VirtualReference.repolarize` with that polarization. The identity rational intertwiner and the factor $q^{-1}$ give `ChangedBy` by `changedBy_repolarize`.

To verify `Realizes`, `realizes_repolarize` retains the multiplier and reduces the two remaining assertions to matching on the original reference with the rescaled form. By `harrisKottwitzVirtualChangeCommutant`, the local equivalences have witnesses in the scalar extension of the generated field. Apply `matchesAway_of_localizes` with its involution for the prime-to-$p$ comparison and `matchesAtP_of_equivalent` for the Dieudonné comparison. Both comparisons use the same $q$. The latter retains the supplied $\Delta$ and period.
