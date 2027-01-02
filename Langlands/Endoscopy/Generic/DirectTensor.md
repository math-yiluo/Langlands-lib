# Character identities below the degree of the selected tensor

`DirectTensorStatement` applies the conditional nonarchimedean
[`DirectCorollary`](DirectCorollary.md) to the two packets needed in
the intertwining argument of AGIKMS, Appendix D.2 and D.4. The restriction
on degrees makes explicit the order of application in Remark D.0.1,
p. 180.

Fix a packet table \(B\), transfers \(D\), a set \(M\) of keys with
connected packets \(X\) over a characteristic zero nonarchimedean local
field, a key \(x\) with tempered blocks, and a sign. The chosen ordered
sides both have keys in \(M\). Assume the sign has nonzero image in the
full component quotient or that both side keys have positive standard
degree. In particular a sign with zero image is allowed in the second
case.

* For every tempered key in \(M\) of degree strictly less than that of
  \(x\), assume ECR1 and, if the connected packet has more than one
  member, ECR2.
* Require `SideTests` at the two chosen keys. For every Whittaker datum,
  a singleton packet requires a subsingleton group or `TableDetection`.
  A larger packet requires `ProperTests`, which includes regular
  comparison and principal tests up to conjugacy on its direct factors.

Then `SideGeneric` holds on each side. The two keys have strictly smaller
degree, are tempered, agree with the table packets at their base data
after transport and satisfy the strong generic pairing at every datum.
The conclusions supply the two inputs of
[`orderedTensorPackets`](OrderedTensor.md). No character identity of
the degree of \(x\) or local intertwining relation is assumed.
