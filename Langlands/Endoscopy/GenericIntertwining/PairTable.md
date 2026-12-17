# Ordered pairs of tempered blocks

In the proof of AGIKMS, arXiv:2410.13504v3, §2.4, pp. 42–44, the
factor for an inversion $(i,j)$ compares two ordered pairs at $s=1$.
Counting or reordering the pairs involves entries outside the original
inversion set. `PairTable F ψ ν π P` supplies the representation-side
polynomials for the entire ordered square of a block shape, including
the diagonal. Here $F$ is the p-adic field of the general linear
groups, $\psi$ is the nontrivial unitary additive character and $\nu$
is self-dual. Each block is irreducible tempered and
$$
L(s,\pi_i\times\pi_j^\vee)=1/P_{ij}(q^{-s})
$$
in the sense of `NormalizedIntertwining.IsBlockPairLPolynomial`.

* `exists_of_tempered` uses admissibility and smooth duality for the
  tempered blocks. The ranks are positive, so the pair existence theorem
  `RankinSelberg.langlandsPairLFactorExistence` applies independently to
  each ordered pair. Choice gives the table.
* `shifted` applies `TemperedStrict.isBlockPairLPolynomial_poleFree` to
  the pair, since $|q^{-1}|<1$. Hence $P_{ij}(q^{-1})\ne 0$.
* `swap` interchanges the two representations in a pair polynomial. It
  swaps the two witnesses for Langlands quotients and applies
  `RankinSelberg.Padic.isPadicSymmetricLPolynomial_comm` to every pair
  of standard modules. In particular $P_{ji}$ also represents the pair
  $\pi_i^\vee\times\pi_j$ in the maximal calculation.
* `transport` takes `Classification.RankIso` in both entries of the
  ordered pair. After substitution of the rank equalities it uses the
  contravariant smooth dual isomorphism in the second variable. Composing
  a quotient with an isomorphism preserves surjectivity and irreducibility.
  The inverse isomorphisms transport the universal condition on standard
  modules back to the original pair.

These arguments concern the automorphic L-factors. Comparison with
parameter factors and transport under a field involution are separate
questions.
