# Restricted cyclic stable descent with its fibre at the CM conjugate pair

`restrictedCyclicStableDescentFibre` proves
`RestrictedCyclicStableDescentFibreStatement` at its four independent universe
parameters. For a prime-degree Galois extension `E/F` of CM fields, a finite
place `v₀ ≠ c(v₀)` of `F` and its complex conjugate, each with a unique place
of `E` above it, a Hecke character `η` of `F` with norm kernel, and a
cuspidal realization over `E` that is stable under every automorphism of `E/F`, has
unitary central character and has supercuspidal components at the two places
above `v₀` and `c(v₀)`, the statement gives four clauses. There is a class `c`
over `F` of which the given class is a weak base change; the twist of `c` by
`η^i` exists for every `i < [E : F]`; a class over `F` has the given weak base
change exactly when it is the twist of `c` by some `η^i` with `i < [E : F]`;
and the exponent `i < [E : F]` of such a twist is unique. Ramification at the
two places is allowed.
[Exact statement](RestrictedCyclicStableDescentFibreStatement.md)

The Lean proof is a composition of two Library results.

- `Langlands.TraceFormula.cyclicStableCuspidalDescentFibreAtNonsplitPlaces`
  proves the same four clauses for every cyclic extension of number fields of
  prime degree that is unramified at the infinite places, at two distinct
  finite places each with a unique place above it, with no CM hypothesis.
  [General statement](../../TraceFormula/CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.md),
  [its proof](../../TraceFormula/CyclicStableCuspidalDescentFibreAtNonsplitPlacesProof.md)
- `Langlands.TraceFormula.restrictedCyclicStableDescentFibre_of_nonsplitPlaces`
  specializes the general statement to the CM setting. A CM field is totally
  complex, so `E/F` is unramified at the infinite places. `Gal(E/F)` has prime
  order, so it is cyclic, and a generator `σ` presents `E` as a cyclic algebra
  of degree `[E : F]`. The two places are `v₀` and `c(v₀)`, and stability of
  the realization under `σ` is the given stability under every automorphism.
  The four clauses are those of the general statement.

Both universes `uF` and `uE` of the two fields and both presentation universes
`uV` and `uW` are passed through unchanged.

This is the restricted form of Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), III.4.2(d), printed
p. 202, with the fibre description from Theorem III.3.1, printed p. 201, and
Lemma III.4.3, printed p. 204.
