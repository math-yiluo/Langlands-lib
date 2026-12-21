# Transposing forms across the terminal quotient

Write $T_k$ for the quotient in degree $k$ by the image of the preceding differential of the normalized Aubert complex of AGIKMS, Appendix B, §§B.1–2. In degree zero the subspace divided out is zero. Assume compact parabolic coset spaces and integral induction duality for each parabolic over the whole group. Then `terminalTranspose` gives an equivalence

$$\operatorname{Hom}_G(T_k A,B^\vee)\simeq\operatorname{Hom}_G(T_k B,A^\vee).$$

The characterization `terminalTranspose_spec` says that the two forms pull back to transposed forms on degree $k$ in the sense of `IsDegreeTranspose`.

To check compatibility with the differential, `agree_differential_single` expands the alternating sum of elementary insertions for two cut diagrams. On a vector supported at one index, the only terms that can contribute are the transitions from that index. They have the same exterior signs on the two sides. For orbit sections, both transitions use the same preimage of the original clopen set. The pairing identity at the target index thus proves the identity for the pulled-back forms.

Lift a form on the quotient to its degree and transpose it there. The preceding argument shows that the transpose vanishes on the image of the differential, since the original lift does. Descend by the quotient universal property, checking equivariance on representatives. Surjectivity of the degree projection and determination by orbit sections give uniqueness. Symmetry of the characterization then proves the inverse laws. This construction is derived for use in studying the induction comparison of Theorem B.2.3(5), pp. 158–159.
