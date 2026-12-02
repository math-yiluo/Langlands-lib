# The Lie algebra of the reductive quotient at depth zero

`moyPrasadReductiveQuotientLie` proves
`MoyPrasadReductiveQuotientLieStatement` for the chosen Moy–Prasad models.
The resulting linear equivalence sends the class of an element of the depth-zero
Lie lattice to its reduction followed by the differential of the quotient map.

Over the maximal unramified integers, the map from the model at depth `t` into
the depth-zero model has smooth connected unipotent special-fibre kernel by
`unramifiedMoyPrasadKernel`. Surjectivity onto the residue points of its
schematic image and smooth reduction identify the reduction of its section
image. When `t ≤ 1` the section image contains the full first congruence kernel.
It is therefore the inverse image of the residue points of the schematic image.

For positive depths at most one these schematic images are nested, since the
integral point groups are nested and the generic evaluation on sections of the
depth-zero model is injective. The proof chooses a depth `s` minimizing the
finite height of the coordinate kernel. For `0 < t ≤ s`, the containment on
residue points gives an inclusion of schematic images. The coordinate-kernel
height comparison makes this inclusion an isomorphism. It follows that the
maximal-unramified integral point groups agree for all these depths. Equality
of smooth-model Lie lattices from equality of those point groups, together
with antitonicity, identifies the strict positive-depth Lie lattice with the
lattice at `s`. The strict positive-depth point group upstairs is likewise the
point group at `s`.

`unramifiedMoyPrasadRadicalPreimage` identifies this point group with the
reduction preimage of the unipotent radical. Surjective reduction and the
algebraically closed residue field give equality of the schematic image and
the radical as subgroup functors upstairs. Compatibility of schematic images
with residue-field extension and fpqc reflection give this equality over the
original residue field. The descended smooth kernel makes the projection to
the image smooth. The level-one congruence model supplies the inclusion of
`𝔪 𝔤_{x,0}` in the lattice at `s`, using `s ≤ 1`.

`SpecialFibreQuotientData.positiveLieLattice_eq` now identifies the constructed
strict positive-depth lattice with the preimage of the Lie algebra of the
radical. The equivalence and its formula on representatives follow from
`SpecialFibreQuotientData.reductiveQuotientLieEquiv`.

The sources are Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Propositions 8.5.16 and 8.5.18, §13.2.6, §13.3.2 and Lemma A.5.13, registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`.
