# Weyl stabilizers on a compact Cartan

`Cartan.noNegative` rules out a negative Weyl stabilizer for any character of the ρ-cover with regular differential on a compact Cartan of a connected real-points group in the sense of `IsConnectedRealPoints`. It does not require that every group element lie in the zero group.

The key point is that the Cartan Lie algebra lies in the Lie algebra of the zero group. Indeed, `CompactCartanSplitCenter` gives vanishing of the split central Lie algebra, so the identity component lies in the zero group. Thus `cartanZeroToCartan` is surjective. If a normalizer element fixes the character, the differential transported by `RhoCoverWeylDifferential` equals the original differential on this image by `isRhoCoverDifferential_eq_on_cartanZeroLieAlgebra`.

To use `imaginarySignature_eq_one_of_sliceWeylRate_eq` from `RhoCoverRegularNumerator`, the proof compares the chosen representative of the Weyl class with the given normalizer element. Their quotient belongs to the Cartan subgroup, hence acts trivially on forms by the definition of that subgroup. The signature theorem now gives $+1$ for the transported positive system, excluding $-1$.

`Frame.chamberSeed` combines this consequence with `Frame.regular` and `Frame.differential`. Given the normalized coroot entries and the chamber data, `Frame.realize` obtains a discrete occurrence of the constructed genuine character with trivial split character by `EllipticSeed.realize` from `ProductRealSeed`. This is a discrete series existence assertion for each choice of signs. Packet membership requires a further identification.
