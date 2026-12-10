# Strict dominance of the compact Cartan half sum

`positiveRootsFinset` enumerates a positive system of a compact Cartan
subalgebra. Its finiteness follows from the root finiteness in
`compactCartanCharacterData`. The theorem `sum_positiveRootsFinset_eq_two_rho`
identifies its sum with twice the half sum of positive roots.
The theorem `isStrictlyDominant_two_rho` shows
that the sum of these roots pairs strictly positively with every positive
root, using the trace form normalization of `rootPairing`.

`iSupIndep_cartanRootSpace` gives independence of the simultaneous
eigenspaces of the commuting Cartan adjoint operators.

For an imaginary root \(\alpha\), the bracket of a nonzero root vector and its
image under the conjugate-linear involution is a nonzero scalar times the
embedded coroot vector. The proof compares their trace pairings with the
Cartan subalgebra and rescales the opposite root vector to obtain
`exists_bracket_eq_corootVector_of_isImaginaryCartanRoot`.
On a compact Cartan, every root is imaginary, giving
`exists_bracket_eq_corootVector`.

The sum of positive root spaces outside the real line through \(\alpha\)
is invariant under both root vectors. If subtracting \(\alpha\) from a
root in this sum gave a negative root, it would express \(\alpha\) as
a sum of two positive roots. The coroot acts on the invariant sum by
a commutator, so its trace vanishes there. Each root space has complex
dimension one. The remaining roots are positive multiples of \(\alpha\),
and their contributions to the pairing are strictly positive. Decomposing
a nonsimple positive root into two positive roots extends the inequality
by induction on the number of roots with smaller value on the chamber's
defining Cartan element.

`regularHarishChandraParameter_add_two_rho` combines strict dominance
with the analytic integrality of \(2\rho\) and the regular shift lemma.
For a dominant \(\lambda\) with \(\lambda-\rho\) analytically integral,
\(\lambda+2\rho\) is a regular Harish-Chandra parameter with the same
positive system.
