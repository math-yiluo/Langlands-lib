# Slots of joined intervals

`intervalJoinSlotEquiv` records where each individual block goes when the interval indexed by $t$ is prepended to the interval indexed by $t.\mathrm{succAbove}(h)$. The latter becomes interval $h$ in the shorter list. The construction uses the lengths in `intervalJoinLengths` and allows zero lengths.

The reverse map `intervalJoinOldSlot` uses `Fin.append` on the joined interval and shifts the interval index back on all others. Every old slot has a preimage in the first segment, the second segment or an unchanged interval. Summing the lengths gives equal cardinalities, proving bijectivity.

`intervalJoinSlotEquiv_array` transports the concatenation identity for `intervalArray` and equality of centres on the other intervals to pointwise equality of all block exponents. Its proof splits the joined interval into the same two segments and evaluates the appended array on each. This lets the array identity from `intervalCentreLine_singletonPole_join` be used with an arbitrary ordering of the original blocks.
