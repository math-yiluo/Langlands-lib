# Lowest compact types and support in normalized induction

`CompactTransfer.inducedTypes` proves `InducedTypesStatement`. The
argument isolates the role of lowest compact types in Delorme–Mezo,
*A twisted invariant Paley–Wiener theorem for real reductive groups*,
§7, in the comparison in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, IV.3.4 (1)–(2).

For each block, normalized induction at zero is nonzero by
`nontrivial_normalizedInduction`. Its compact restriction is unitary by
`normalizedInductionCompactUnitary`. Apply
`CompactUnitary.exists_irreducible_intertwiner` to the whole maximal
compact subgroup, pull the matrix representation back from the top
subgroup, and use irreducibility to turn the nonzero map into an
embedding. This gives one occurring compact type. The compact picture
equivalence intertwines the action at any two exponents by
`compactParameterChange_action`. Composing embeddings thus brings all
occurrence tests and trace generators to exponent zero.

Choose a shortest occurring type for each label by minimizing length
among a finite set of representatives up to the length of any one
occurring type. Occurrence pulls back along equivalences and length
is unchanged. For each real bound, every label with minimum below
or equal to the bound has a lowest type in the corresponding finite
set of representatives. Separation makes each such representative
lowest in at most one label. Hence only finitely many labels meet the
bound. This applies to the length of any fixed occurring type and
gives the finiteness hypothesis for `traceOccurrence`. The latter
supplies the left type detection rule and the uniform support bound.

Order two distinct labels by strict increase of their minimum lengths.
The finiteness just proved gives finite lower intervals. If a lowest
type of one label occurs at another, the other minimum is at most its
length. Equality makes the type lowest in both and forces the labels
to coincide. This supplies the triangularity required by `Interpolation`.
Finally, for each side of a `SingleBlock` lift, restrict the finite
representatives to the desired set of types. The left set of lowest
types and the right length sublevel are closed under equivalence.
Precomposing intertwiners with these equivalences leaves their images
unchanged, so the same lift works with the finite representatives.
