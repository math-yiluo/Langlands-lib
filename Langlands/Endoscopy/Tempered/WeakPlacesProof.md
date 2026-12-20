# Determinants and finite places of the assembled parameter

`weakPlaces` proves [the finite-place statement](WeakPlaces.md) using
[the support and genericity of the assembled sum](WeakAssemblyProof.md).

Evaluation at the specified element of the local multiplicative group is
a monoid homomorphism on Hecke characters. It passes through the product
and each multiplicity power, so the determinant identities for the
individual summands give the claimed formula. In the ordinary case
squaring kills each factor. For the symplectic target each alternating
block has trivial character, and on every other block the even exponent
already kills the quadratic character.

Each localized entry has a parent in the global support, hence comes from
one of the chosen simple classes. This transfers diagonalization in the
ordinary case. In the unitary case it transfers the inertia and Deligne
tests at every prime above each prescribed finite place. Together with
genericity and the assumed field condition this gives the unitary result.

For the ordinary sparsity bound, first remove repetitions of the global
entries. Move the ramification filter into the multiset expansion of this
list. Each resulting multiset has size at most one, and a nonempty one
must come from the exceptional index. Thus any two contributing entries
agree. Induction on the list without repetitions gives the bound on the
entire expansion. This counts local occurrences with their multiplicities
even if different global entries give equal local characters.
