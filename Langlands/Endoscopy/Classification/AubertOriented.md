# Oriented blocks and standard cuts in the connected Aubert sum

`PacketTable.Transfers.OrderedCuts.principalLabels` identifies the ambient
indices of ordered cuts at zero with the standard principal labels. Its input
is a relabelling of the ordered rows by `packetRows` at zero. It returns a
bijection together with equality of the ambient rank and the principal split
rank at corresponding labels. Thus the two alternating sums have the same
sign at each label.

This comparison follows from the two indexing conventions in
`EndoscopicOrientedSigns` and `LocalPrincipalSigns`. The block list in an
oriented row runs in reverse flag order. Outside the split even family,
`plainEquiv` discards the forced false bit and reverses the list, and the
result follows from `PrincipalCuts.flagEquiv` in `AubertFlags`.

## Split even indices

Write \(r\) for the width. The oriented convention excludes lists of total
\(r-1\) when \(r>0\). The principal convention instead omits a final flag
block of size one from a full flag of total \(r\). In the reversed list this
block is the head. `trim` removes it exactly in that case, and `extend`
inserts it exactly when the shortened total plus one equals \(r\). The
orientation bit must be false in these cases. The two operations are inverse.
In the shortened description `Short`, a full list cannot have head one and
the bit can be true only on a full list with head greater than one.

`mem_positions` expresses the cuts as positive prefix sums using
`BlockShape.mem_cuts_iff`. Bounding these sums and inspecting the last two
possible positions gives two tests for the reflected cuts of the reversed
list, denoted by `flagCuts`. For a list of total \(s\),

* `middle` holds exactly when \(r>0\) and \(s=r\).
* `merged` holds exactly when \(s+1=r\) or when \(s=r\) and the head is one.

These tests include widths zero and one. They turn the standard label
conditions into precisely those of `Short` by `flag_standard`. Reflection
and recovery of the lower cuts give the bijection `orientedEquiv`. The rank
of the reflected cuts counts the shortened blocks. For a shortened list the
second case of `merged` is impossible, so the split \(\mathrm{SO}_2\)
correction adds exactly the block restored by `extend`. This proves
`orientedEquiv_rank`.

## Application at zero

`rowEquiv` uses the connected row rank and type to select the appropriate
bijection. Zero belongs to the plus subgroup, so the ambient row of
`packetRows` at zero is connected. Composing with the given relabelling
proves the rank assertion of `principalLabels`.
`GLComparison.PrincipalData.normalized_of_packetRows` applies
`normalized_of_induction` from `LocalAubertCommon`. It requires the model
duality, the ambient induction identity and equality of the parabolic, Levi
and unipotent subgroups under this bijection. The index calculation alone
does not establish those geometric equalities or either transfer identity.
