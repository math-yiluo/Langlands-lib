# Unweighted traces on the Arthur plane

This is a specialization of the packet comparison in AGIKMS §5.4 to
the block of the Arthur plane of \(\mathrm{SO}_3\) and the factors of
its endoscopic splittings. `PlaneBlock` describes their component
quotients. The degree \(d\) is two for a plane and zero for an empty
factor.

`AubertRow.PlaneComparison` identifies the occurrences of a single
packet with those at its exchanged parameter, with labels given by
the model duals. For each old label it requires the model character
computation and that the supporting rank be congruent to \(d/2\)
modulo two. No comparison of pairings is an input.

`old_plane_trace` uses surjectivity of the exchange isomorphism and
of the quotient map to transfer the vanishing of the whole component
quotient to the exchanged parameter. Thus its point distribution is
the sum of the old traces divided by the index of the identity
subgroup on points. `current_trace` gives the new point distribution
on the allowed component as the sum of the virtual traces multiplied by
\[
  (-1)^{d/2}\,[G(F):G^\circ(F)]^{-1}.
\]
The proof reindexes the sum by the occurrence equivalence and uses
the model character computation. The two signs cancel by the given
parity. Equality of the groups allows the same index in both formulas.
`Side.point_atKey` transports a connected test and its distribution
to an identified key of the table.

For the degree two block the two summands in any splitting are the
entire block and the empty multiset in one order or the other. Since
the empty sign is one, the ratio in the prescribed pairing is one.
The component characters evaluate at zero, giving `prescribed`.
Injectivity of the model dual transfers multiplicity freedom from the
original packet in `multiplicityFree`.
