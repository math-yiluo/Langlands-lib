# Two lower packets for a word in the intertwining argument

AGIKMS, Remark D.0.1 and Appendix D.2, pp. 180–181, use the generic
packet assertion for endoscopic factors in the course of the induction.
`OrderedTensorStatement` and `orderedTensorPackets` give the following
nonarchimedean specialization for the target of `SelectedTensorStatement`.

Take a packet table \(B\), a choice of transfers \(D\) on the whole
table, and connected packets `TablePackets` \(X\) over a set of keys
\(M\) for a local field of characteristic zero. At a key \(x\) assume
all Arthur block dimensions are one. Choose any sign whose two prescribed
twisted factors have keys in \(M\). Require either a nonzero image of
the sign modulo the central relations or positive standard degree on
both sides. The latter condition also covers some signs with zero image.

Use either of the following lower degree hypotheses, with \(N\) the
standard degree of \(x\).

* `GenericBelow` gives a unique generic member with trivial pairing for
  every Whittaker datum on every tempered key in \(M\) of degree less
  than \(N\).
* `OrderedBelow` gives the inputs to `OrderedTableStatement` throughout
  this same range. These consist of the trivial singleton or the
  calibrated principal identity for singletons, and selected pure ECR2
  with the product, normalization and regular comparison conditions
  for larger packets.

Then each side has strictly smaller degree and is tempered. On transporting
the connected packet to the actual twisted parameter, its full packet at
the base datum is the transported table packet. At every Whittaker datum
it has a unique generic member with trivial pairing.

For a `TablePlace` use \(x\) and the sign of its word. The function
`orderedTensorPackets` takes these two `SideGeneric` conclusions, a
product realization, the two base charts and two finite families of
Whittaker data. It constructs `TablePlace.TensorPackets` with those
families and the specified packets. The source key need not belong to
\(M\). No identity or intertwining relation at degree \(N\) enters this
construction. The separate source, orbital, lattice and matching hypotheses
in `SelectedTensorStatement` are still needed for the regular test.
