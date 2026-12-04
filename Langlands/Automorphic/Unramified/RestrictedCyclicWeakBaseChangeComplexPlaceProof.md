# Restricted B7

Module `Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeComplexPlaceProof`.
The theorem `restrictedCyclicWeakBaseChangeComplexPlace` proves
[`RestrictedCyclicWeakBaseChangeComplexPlaceStatement`](RestrictedCyclicWeakBaseChangeComplexPlaceStatement.md)
at independent universe levels `uF uE uV uW` for the two fields and the two spectral
presentations, with no premise.

The statement concerns a CM field `F`, a cyclic extension `E/F` of prime degree and an auxiliary
finite place `v₀ ≠ v̄₀` of `F` with a single place of `E` above each of `v₀` and `v̄₀`, for
cuspidal classes with unitary central character that are supercuspidal at these places. It has
two clauses at the complex places of `F`. If `T` over `E` is a weak base change of `S` over
`F`, then `S` has a parameter list at `v` exactly when `T` has its transport at each place
above `v`. If `S` is a weak induction of a `T` that is not Galois stable, then `S` has the
Langlands sum of the parameters of `T` at the places above `v`. As the statement's Markdown
explains, this is a restricted parameter consequence at the complex places of Arthur–Clozel,
*Simple algebras, base change, and the advanced theory of the trace formula* (1989),
Chapter III, Theorem 4.2 and Theorem 5.1.

The proof applies
[`restrictedCyclicWeakBaseChangeComplexPlaceReduction`](RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof.md),
which derives the statement from the restricted complex-place compatibility of weak lifts, to
[`restrictedCyclicBaseChangeComplexPlaceCompatibility`](RestrictedCyclicBaseChangeComplexPlaceCompatibilityProof.md),
which proves that compatibility from the cofinite Euler matching of pairs and the comparison of
archimedean gamma orders. Both are theorems without premises, so no form of strong cyclic base
change (`CyclicStrongBaseChangeSupportStatement`) is used.
