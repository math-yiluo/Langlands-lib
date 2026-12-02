# Reversal of the full segment Jacquet tensors

`segmentEndpointJacquetReversal` uses `SegmentFullJacquetStatement` to
identify the normalized Jacquet module of the socle with the increasing
external tensor and that of the special head with the decreasing
external tensor. The uniform block shape equals its reversal. Before
applying the full Jacquet formulas, `segmentInducedIsoOfRepresented`
transports the head quotient to the supercuspidal representative of the
segment beginning supplied by the socle witness. `glCuspidalTensor`
gives quasicuspidality of the increasing tensor, which passes to the
socle Jacquet module by equivariant equivalence.

The pullback defining transport from the reversed Levi to the original
Levi is along inverse conjugation. `leviConjugation_outerReverse_symm`
identifies it on these equal-size blocks with reversal of the block
coordinates. The reindexing equivalence `FiniteTensor.reindexEquiv`
for `Fin.revPerm` takes the increasing tensor to the decreasing tensor.
Composing with the two Jacquet equivalences identifies the transported
socle Jacquet module with the head Jacquet module.
[Full segment Jacquet formulas](../../AllFieldBZ/Representation/Classification/SegmentFullJacquetStatement.md)
