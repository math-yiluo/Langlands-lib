# Ordered orbital matching under the Arthur interchange

In Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, Theorem 5.4.1, the endoscopic character argument
uses matching tests for the original parameter after interchanging the
two SL₂ groups. `PacketTable.AubertFamily.endoscopicKeys_of_rows` derives
this step in the ordered orbital model of `OrderedLevi`. It takes an
alignment whose representative comes from a bijection of good occurrences,
as in `AubertFamily.alignment`.

## Comparison on each group

`SameOrbitalRow` pairs terms of finite sums by a bijection preserving
weights. If the second representative is \(y\), the first must be
\(h^{-1}\cdot y\). The change of variables on stabilizer quotients
is induced by \(j\mapsto hj\). Preservation of the quotient measures
follows from `Generic.OrbitTransport.measure` for the identity group
automorphism, using the supplied Haar comparisons. On representatives
the two integrands agree by the action law. Reindexing the sum proves
equality of the orbital distributions on every test. `CompareRows`
allows an equality of the underlying local groups, including their
specified measures and identity components.

`LocalGroup.OrderedOrbits.Covers` requires each equation at the original
parameter to come from a single equation at the swapped parameter. All
three rows correspond at the same regular index. Evaluation on a tensor
is the product of its two evaluations, so the three comparisons transport
the matching equation, in the given order.

## Tests and support

Each factor's `Side.atKey` is transport along an equality and is
surjective. Lift the connected test at the original key of that factor
and check that its underlying test agrees after transport. On the full
group the determinant computation for `Swap.Blocks.support` preserves
the required component. Apply `OrderedCuts.Realizes` on the two supported
pairs to pass between the packet matching relation and the orbital equations.
The two realizations and the simultaneous row comparisons, including the
weights and measures, are geometric hypotheses of this result.
