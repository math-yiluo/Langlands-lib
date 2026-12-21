# One Jacquet comparison per induction case

`StarChosenStepsStatement` assembles the four branches of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§7.2–7.6, for marked occurrences over a fixed field. It
uses the initial packet calculation, the block shape and direct sum
results, the Jacquet rules, and the component implications in
`StarStepLemmas`. The ambient group has the packet input and the Weil
label type is equivalent to the irreducible basis at the chosen place.

For each case in range whose Weil labeling is surjective, assume a
`StarChosenRow`. It contains the parabolics, a Jacquet table with the
previous derivative property, and one Jacquet comparison with
`StarBranchInputs` for this choice. A label that is absent from the
inducing parameter can occur on the ambient row. Choosing the comparison
before asking for the branch inputs allows its embedding to take this
extra label into account.

The conclusion gives `StarPacketSteps` on the whole specified domain,
including cases whose labeling misses some irreducibles. It leaves the
existence of the chosen rows as a separate hypothesis.
