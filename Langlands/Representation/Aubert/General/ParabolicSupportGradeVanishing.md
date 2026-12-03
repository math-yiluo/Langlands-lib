# Vanishing of a parabolic support grade

For the support filtration of \(r_Q\circ i_P\) with semidirect
decompositions \(P=M\ltimes U\), \(Q=L\ltimes V\), let \(w\) represent
an orbit through \(P w^{-1}\). Assume that the Levi projection from
\(Q\) preserves \(Q\cap wPw^{-1}\). The theorem
`subsingleton_jacquetSupportFiltration_graded` applies when a subgroup
\(N\le M\) that is a limit of compact subgroups satisfies
\(wNw^{-1}\le V\) and every vector of the inducing representation lies
in the \(N\)-coinvariant relation subspace. It also uses the topology,
closedness, compactness of \(P\backslash G\) and radical compact
containment hypotheses of the support orbit comparison.

The inducing half modulus is trivial on \(N\) by compact
containment, so the covariance action on its image is the original
inducing action. Inclusion into \(\{p\in P:w p w^{-1}\in V\}\)
then puts every coefficient in the coinvariant relation subspace for
that subgroup. The compact induction vanishing result
`CorrectedFiltration.orbitCompactInduced_mem_relations` implies that
every vector in the orbit piece maps to zero in its \(V\)-coinvariants.
Finally `jacquetSupportOrbitIso` transports the resulting
subsingleton to the actual filtration grade.

This is a deduction from the compact orbit and exact Jacquet
comparisons. For cuspidal induction, one can take \(N\) to be the
radical of a proper parabolic of the source Levi, giving the
vanishing mechanism of Bernstein–Zelevinsky §2.13.
