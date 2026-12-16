# Packet factors from the twisted constituent formula

This construction implements the two initial orders in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C.2, Lemma C.3.1 and Corollary C.4.2](https://arxiv.org/abs/2410.13504v3). It uses a finite tensor expansion for the part of an extended Jacquet module fixed under twisting. The expansion identities in the twisted space are hypotheses.

`Selection` chooses an admissible irreducible outer type with extension and a finite family of `TensorPiece` occurrences. Its value is the sum of their selected middle characters. `Absent` rules out an ordinary equivalence to any outer factor in this family. `value_zero` then follows by summing the zero distributions. `reduced` applies a linear realization of this sum to prove vanishing of a derivative given its expansion. This lemma can be applied at a lower rank with a different middle group.

`Single` gives both ordinary factor equivalences at one index and excludes any further match on the outer factor. By `TensorPiece.sum_single` the total value equals the twisted distribution of that occurrence's multiplicity representation. `Single.equiv` identifies this representation on the ordinary group by applying the tensor calculation to the reindexed outer factor.

`Spectrum.SmallFactor.ofReduced` takes the same nonempty multiplicity-free packet at both ends and an empty set of selected copies. It uses the identity at order zero and assumes the transferred packet is killed by the twisted derivative. `ofPieces` takes a singleton set of copies, a nonempty multiplicity-free target, and a single match. It assumes the source derivative is realized by the selection sum and the transferred target by its specified extension through the same linear map. The ordinary target is admissible and irreducible. Given vanishing of the derivative of this transferred target, `ofExtensions` supplies the positive sign and the next vanishing. In both constructions the vanishing hypothesis can come from `Selection.reduced`.

Determining the actual constituent lists and verifying transfer, the twisted expansion, and the occurrence tests for a given parameter are separate mathematical inputs.
