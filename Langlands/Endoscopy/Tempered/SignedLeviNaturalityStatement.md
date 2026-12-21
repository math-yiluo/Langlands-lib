# Naturality of the shifted extension on a signed Levi

This is an internal step between the scalar comparison of §1.10 and
restriction to a connected Levi in Appendix D.2 of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
pp. 30 and 181–182. Its hypotheses use the signed presentation of
`Classification.LeviSignedTrace`.

Fix a word with Weyl image $w$ and residual component $s$. For every
occurrence $k$ of the residual packet write $c_k$ for its support class,
$\rho_k$ for the chosen full residual representation and $q_k$ for its
pairing with $s$. The full Levi representation $\tau_k$ is the external
tensor product of the fixed GL product and $\rho_k$. Assume that equal
residual labels have equal pairings and that $\epsilon$ satisfies
`ResidualComponent` at $s$. Assume `ScalarAt` on each occurrence, meaning
that the extension for the lift is $q_k$ times the signed GL operator
tensored with the identity. This is the scalar comparison obtained from
the product trace identity under the hypotheses of `LeviFactors.scalarAt_sign`.

`SignedLeviNaturalityStatement` gives extensions for the automorphism of
the lift followed by conjugation by $(1,\epsilon)$. Their maps are exactly
`R.shifted`, obtained by left multiplication by $\tau_k(1,\epsilon)$.
For the subgroup consisting of all GL tuples and the connected residual
group, every intertwiner $f$ between the restrictions of $\tau_j$ and
$\tau_k$ satisfies $f A_j = A_k f$. This includes arbitrary maps on
multiplicities. The reason is that GL slices of $f$ are scalar by Schur's
lemma, and residual slices commute with $q_k\rho_k(\epsilon)$ by
`ResidualNaturalityStatement`. This gives the `NaturalOn` input to
`LeviOccurrenceDescentStatement`. No choice of splitting is part of the
conclusion here.
