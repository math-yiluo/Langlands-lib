# A doubled weight on the identity torus

The two-copy packet in the proof of AGIKMS (arXiv:2410.13504v3), Lemma
7.2.2(3), printed pp. 123–124, motivates the sign comparison in §7.3.
For a split plane above the zero-dimensional group, the relevant induction
starts on the identity torus. `InitialBinaryTestsStatement` is a derived
criterion for recognizing its character in the full packet. It uses the
principal matching relation with a specified character on this very torus.

Fix a good tempered occurrence on a packet table. Assume that its key is
presented, that the principal character relation ECR1 holds there, and that
the identity subgroup is abelian of index two. For a character `χ` on this
subgroup, `Matching` requires the following data at arbitrarily small levels.
Inside each open subgroup choose a compact open subgroup of the identity
component. For each torus element `z`, the translate by `z` of the normalized
indicator of this subgroup must have a principal match whose extended trace,
multiplied by the index attached to the group kind, is `2 χ(z)`.

Then `χ` has open kernel, and each occurrence of this packet contains a
nonzero `χ`-eigenvector upon restriction to the identity subgroup. This
criterion assumes the matching and the trace evaluation. It is formulated
for an arbitrary table and does not choose an identification of the torus
with the multiplicative group of a field.
