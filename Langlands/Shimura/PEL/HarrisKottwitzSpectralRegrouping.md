# Infinitesimal equivalence in the Harris spectral sum

Kottwitz fixes the real isomorphism classes in \(\Pi_\infty\) with prescribed
central and infinitesimal characters and uses a Hecke function to isolate
the chosen finite adelic representation. The results here compare two
choices of finite real families at a fixed finite representation. Harris
multiplicity agrees for infinitesimally equivalent representatives.

An isomorphism of the two \((\mathfrak g,K_\infty)\)-modules, tensored with
the identity of the finite adelic representation, intertwines all three
actions in `automorphicMultiplicitySpace`. The proof checks the
intertwining identities on pure tensors. Precomposition with the two
mutually inverse tensor maps gives a linear equivalence of the
multiplicity spaces, and their complex finranks agree.
`automorphicMultiplicity_eq_of_finitePartEquiv` compares the multiplicities
for compact-finite parts in possibly different Hilbert-space universes.

If the common \((\mathfrak g,K_\infty)\)-module is irreducible, both
representations are unitary on the norm-one group, and their full central
characters agree, `harrisGKDetermination` gives an equivalence up to the
sign of the real multiplier. The Harris rank alternative makes the
multiplier positive, so the resulting Hilbert equivalence intertwines
the full real actions.

`sum_automorphicMultiplicity_mul_trace_eq_of_infinitesimalCoverage` compares
two finite lists at a fixed finite adelic representation. It filters each
list by dual infinitesimal character and nonzero Harris multiplicity. The
discarded terms vanish by the trace hypothesis or by their multiplicity.
Coverage in both directions and pairwise infinitesimal inequivalence give
a bijection between the filtered lists. For every match, the equivalence
of real realizations transports the trace, and uniqueness of the trace
and invariance of Harris multiplicity identify the two summands.

For Kottwitz's real isomorphism classes and finite Hecke isolation, see
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §1, p. 657, and §4, pp. 660–661.
The source identifier is `kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
