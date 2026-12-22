# Representatives in the surviving cell

`removedParabolicFamily` packages the standard families after complementing their indices. For a retained set $I$, the terminal degree is the number of simple roots minus $|I|$. Write $I'$ for the associated subset, $s_0$ for its complement and $i_0$ for `associatedGrade cs I`.

`exists_surviving_section` assumes that the radical at $I$ is a limit of compact subgroups, the Bruhat cells cover the group, the incoming graded differentials above $i_0$ are surjective, and the support hypotheses at $(s_0,i_0)$ hold with element $m$. Every vector in the normalized Jacquet module at $I$ of the terminal quotient is then represented by a section of the $s_0$ summand supported on
$$
P_{I'}m^{-1}P_I.
$$
The representing map includes the summand, projects to the terminal quotient and takes the Jacquet class.

The proof uses `cokernelCoordinate_surjective` with the concentration and degree-zero bounds of `AssociatedLeviSupport`. A vector in this coordinate step lifts by definition to a section supported on the upper support set. The lower support set is empty, so the support difference formula places the section in the stated double coset. The lemma `coordinateLinear_mk` identifies inclusion of its Jacquet coordinate with the Jacquet class of its original inclusion by evaluating the finite product comparison at every coordinate. Finally `jacquetSharpCokernelIso_projection_nat` identifies the cokernel calculation with the actual Jacquet class after terminal projection.

This representative form of the associated Levi calculation allows the support to be tested in an open cell for the opposite induction comparison of AGIKMS, Appendix B.1–B.2.
