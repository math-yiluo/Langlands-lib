# Isomorphism invariance in the factors of the metaplectic tensor product

`coveredLeviBlockPowerTensorIso` takes isomorphisms of the given genuine
representations on all blocks. Restrict each isomorphism to the
determinant-power preimage and take the external tensor of the resulting
equivalences. Surjectivity of the central product projection shows
equivariance for the descended tensor on the determinant-power Levi.

`IsGenuineMetaplecticTensorProduct.of_block_isos` composes the witnessing
map with the inverse of this tensor isomorphism. It witnesses nonvanishing
on the image of the original witness vector. Irreducibility and the
ambient central character refer to the same Levi representation in both
predicates.

The determinant-power tensor is the construction in Kaplan, Lapid and
Zou, Representation Theory 27 (2023), §4.2, pp. 1064–1066.
[Journal article](https://doi.org/10.1090/ert/659)
