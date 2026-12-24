# Opposite representatives for the Weyl quotient

For a Weyl lift \(w\) from \(P\) to \(Q\), the integration domain consists of
left cosets in \(N_Q\) by \(N_Q \cap wN_Pw^{-1}\).
`WeylLift.hasOppositeRepresentatives` shows that each coset contains an element
of \(N_Q \cap w\overline N_Pw^{-1}\). The inverse of this element also lies
in that subgroup, as required by the kernel convention.

This is a geometric consequence of restricted root decomposition and contraction.
The submodules `forwardSpace` and `reverseSpace` are the intersections of
\(\mathfrak n_Q\) with the transports of \(\mathfrak n_P\) and
\(\overline{\mathfrak n}_P\), respectively. Independence of restricted root
spaces gives disjointness. The inverse transport of any positive root of \(Q\)
has nonzero evaluation on the regular element of \(P\). Its sign puts the entire
root space in one of the two submodules, proving that their sum is
\(\mathfrak n_Q\).

The local exponential product theorem for linear Lie groups now applies to the
image of \(N_Q\) in the ambient algebra's units. The negative regular flow of
\(Q\) contracts every \(n\in N_Q\) into the resulting identity neighborhood.
Write this contracted element as a product of exponentials in the two submodules.
Exponential equivariance places the inverse transports of the two factors in
\(N_P\) and \(\overline N_P\). Reversing the flow preserves both conditions
because the split flows correspond under conjugation and normalize the radicals.
This gives `exists_radical_factors`. Taking the second factor gives the stated
representative, with no uniqueness or measure assertion needed.
