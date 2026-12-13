# The diagonal Levi class system for GL₂

`rankTwoLeviClasses` specializes the indexing in `BaseChange.IsLeviClassSystem`
to the two singleton blocks. It supplies the same representatives for the
ordinary and covered induced character formulas. These are internal consequences
of the diagonal embedding and characteristic polynomial formulas.

For $g^{-1}\operatorname{diag}(d)g$ with distinct entries, the representatives
are the original and transposed pairs of scalar blocks. The corresponding
conjugators are $g^{-1}$ times the two permutation matrices. Conjugation within
the Levi fixes each pair since all its elements are singleton scalar blocks.
Their first determinants distinguish the two pairs. To prove exhaustion,
evaluate the common characteristic polynomial at each diagonal entry of a
candidate representative. Each entry must equal one of the two given roots.
Regularity excludes repetitions. For a class disjoint from the split torus,
`rankTwo_isLeviClassSystem_empty` gives the empty list.

`rankTwo_split_of_regular_power` uses the singleton Levi centralizer of a split
regular power to diagonalize its root in the same basis. It applies to every
root, including the argument of the lift itself.

For a nonarchimedean local field, `rankTwoLeviClasses_weight` multiplies the
weighted sum by the ambient Weyl factor. Each relative discriminant equals the
ambient discriminant on the corresponding diagonal element by
`kp_weylDiscriminant_diagonal`. Conjugation preserves the Weyl factor, which is
positive by regularity, so both weights cancel and the result is the sum of the
two supplied values.
