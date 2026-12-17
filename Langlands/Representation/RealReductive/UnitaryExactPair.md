# Orthogonal splitting in unitary Hilbert models

`HilbertRepresentation.IsComplementaryPair π σ τ S` specifies two surjective
linear isometries onto \(S\) and \(S^\perp\) in the Hilbert space of \(π\).
After inclusion in that space they intertwine the actions of \(σ\) and \(τ\)
with the action of \(π\). This definition allows all three Hilbert spaces to
lie in different universes.

Suppose all three representations are admissible and unitary, the two outer
representations \(σ,τ\) are irreducible, and their Harish-Chandra modules
occur in a short exact sequence
\[
0\longrightarrow X_σ\xrightarrow{f} X_π\xrightarrow{g} X_τ\longrightarrow 0.
\]
`GKModule.HasShortExactSequence.exists_complementaryPair` gives such a pair
on a closed subspace and its orthogonal complement. The proof is a consequence
of the subspace and quotient results in `HilbertOrthogonalQuotientProof` and
the unitary equivalence theorem `exists_linearIsometryEquiv_of_harishChandraEquiv`.

1. Put \(U=\mathrm{im}(f)\) and let \(S\) be its closure in the Hilbert space.
   Admissibility gives invariance of \(S\) and \(S\cap X_π=U\). Thus
   `harishChandraInvariantSubspace` gives an injection with the same image
   as \(f\). Identifying the two domains via the image intertwines both
   actions.
2. `harishChandra_orthogonalQuotient_ker_closure` gives a surjection with
   kernel \(U\). Since \(U=\ker(g)\), both target modules are equivalent
   to the quotient by \(U\).
3. Unitarity makes \(S^\perp\) invariant, so compression there agrees with
   restriction. Both new Hilbert actions are unitary. The two module
   equivalences now give the asserted surjective equivariant isometries.

For outer terms in a common universe,
`RealReductiveGroup.isAdjacentLimitSum_of_shortExactSequence` combines the
isometries as a sum indexed by `Bool`. The preimages of the two orthogonal
projections of a vector give a preimage under the sum. This recovers the
orthogonal sum even for equivalent outer terms.
