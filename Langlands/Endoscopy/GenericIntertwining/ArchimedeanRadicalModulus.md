# Trivial modular characters for the Weyl integration subgroups

The group of integration \(N_Q\), the subgroup
\(N_Q\cap w N_P w^{-1}\), and its complement
\(N_Q\cap w\bar N_P w^{-1}\) are unimodular. Here the modular character
is intrinsic to each subgroup. Conjugation by a Levi element acting on
one of these groups can still scale its Haar measure.

The proof uses a contracting family of automorphisms. For an embedded
topological group stable under the split flow, `restrictedFlow` lifts
each time of that flow to a continuous group automorphism. The inverse
uses negative time. On a locally compact group the modular character is
continuous and invariant under continuous group automorphisms. Thus
`modular_eq_one_of_splitFlow` shows that an element contracted to the
identity has modular character one.

The negative regular flow of \(Q\) contracts every element of \(N_Q\).
It also preserves the intersection and its complement. Indeed, moving
the flow across \(w\) gives a split flow at \(P\), and the Levi of \(P\)
normalizes each of its two radicals. Applying the contraction argument
gives `modular_radical`, `modular_intersection` and `modular_complement`
under their respective local compactness instances.
