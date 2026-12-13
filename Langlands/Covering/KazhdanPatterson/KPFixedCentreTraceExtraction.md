# Extracting a subspace from a product trace identity

The product of local traces on p. 105 of Flicker and Kazhdan,
*Metaplectic correspondence* (1986), follows the choice of two auxiliary
tests in (20.1). `HasKPFixedCentreProductTrace` describes the form of
identity that allows the product character argument to determine a subspace
of the automorphic quotient. It is an internal sufficient condition.

Fix the coefficient character `ε` and the character `Ω` of the full covered
centre. Let `P` be any finite type of places, `G v` the local groups with maps
`j v` into the adelic extension, `μ v` Haar measures, and `τ v` prescribed
admissible representations. There must be a family of actual genuine discrete
subspaces `X i` with central action `Ω`, each satisfying a predicate `R` and
isotypic along `j v` for an irreducible admissible `π i v`. Every genuine
discrete subspace with this central action satisfying `B` must lie in the
closed span of the family. For all tuples of Schwartz–Bruhat functions, the
sum over `i` of the products of the distribution characters of `π i v` must
converge in the `HasSum` sense to the corresponding product for `τ v`.
Multiplicity is counted by indexing the summands separately.

`R` can record lifting outside an exceptional set and any information forced
by the auxiliary tests. `B` specifies which competitors the span must contain.
These two predicates may differ. The normalization is essential. An arbitrary
nonzero scalar multiplying the sum could absorb a multiplicity.

## Proof of `HasKPFixedCentreProductTrace.extract`

Suppose all `τ v` are irreducible. The theorem
[`Character.productTraceMultiplicityOne`](../../Representation/Character/ProductTraceMultiplicityOne.md)
gives an index `i` equal to every other index and local equivalences from
`π i v` to `τ v`. To transfer isotypy, precompose each intertwining map with
the inverse equivalence. Surjectivity preserves nonvanishing and gives the
same ranges, hence the requisite inclusion in the closure of their sum.
This is `IsKPL2RightTranslationIsotypic.of_equiv`.

The closed span lies in `X i` because all summands coincide and `X i` is
closed. A competitor satisfying `B` is thus a nonzero closed invariant
subspace of `X i`. Irreducibility of `X i` gives equality as subspaces.
The argument neither supplies the trace identity nor proves that the
auxiliary tests account for every competitor.
