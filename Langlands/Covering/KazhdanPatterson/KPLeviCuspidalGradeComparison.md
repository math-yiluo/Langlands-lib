# Transport of cuspidal geometric grades

This module compares relative subgroups of the ambient covered Levi
\(\widetilde M_K\) with the covered Levi induction and Jacquet models
of `CoverStandardFamily`.

For \(B\subseteq I\), the radical for \(B\) restricted to the source
Levi is a limit of compact subgroups by closed subgroup restriction.
`kpLevi_mem_coinvariants_ker_of_jacquet_zero` turns subsingleton
normalized Jacquet restriction for \(B\) into membership of every
vector in the ordinary coinvariant relation subspace. The
normalization is an action twist of the same quotient. The proof uses
`Jacquet.Localization.relations_one` and transports the relation
subspace along the identification of the two realizations of the
radical.

For \(B\subseteq J\subseteq K\), the nested target parabolic has its
semidirect decomposition by restriction and its compact quotient by
transport from \(\widetilde M_J\). For a minimal permutation carrying
each \(I\)-block inside a \(J\)-block, take
\(B=\texttt{conjugateRoots}\ I\ w\).
`kpLeviSurvivorLeviEquiv` identifies the relative Levi for \(B\) with
the inducing Levi by inverse conjugation. `kpLevi_survivorInductionIso`
uses `GroupTransport.inductionIsoApp` to transport normalized induction
to \(\widetilde M_J\). An identity linear equivalence identifies the
transported inducing action with the action of the conjugate of
\(\rho\), and the induction functor maps this equivalence to the
desired isomorphism.
