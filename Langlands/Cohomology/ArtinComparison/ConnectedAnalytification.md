# Connectedness of analytification as input to the comparison unit

## Statement

`ConnectedAnalytificationStatement` is the proposition: for every scheme
\(X\) over \(\operatorname{Spec}\mathbf C\) whose structure morphism is
smooth and quasi-compact (so \(X\) is smooth of finite type over
\(\mathbf C\)), if the Zariski space of \(X\) is connected then the space
`complexPoints X` of complex points, with the classical topology, is
connected.

This file states the proposition and does not prove it. It is the case of a
single connected component of the comparison used for degree zero in
J. S. Milne, *Étale Cohomology* (1980), III §3, discussion of the case
\(i=0\) of Theorem 3.12 before Lemma 3.14, printed p. 118 (PDF p. 132,
`milne-1980-etale-cohomology`), where the degree-zero comparison for a
finite constant coefficient group is reduced to the equality of the numbers
of connected components of \(X\) in the classical and Zariski topologies.

## Consequence

`artinComparisonUnit_of_connectedAnalytification` proves that
`ConnectedAnalytificationStatement` implies `ArtinComparisonUnitStatement`
(module `Leray`): for every smooth quasi-compact complex scheme \(X\), every
commutative ring \(R\) and every finite locally constant étale sheaf of
\(R\)-modules \(F\) on \(X\), the comparison unit at \(F\) is an isomorphism.

## Proof

The theorem applies `isIso_unit_of_connected_trivializations`, so it
suffices to prove `HasConnectedFiniteTrivializations X R F`, that is, to
refine every pointed étale neighborhood \(U\) of a complex point
\(x\) of \(X\) by a pointed étale \(V\to U\) with connected \(V(\mathbf C)\)
on which \(F\) becomes constant with finite value. This is the private
lemma `trivializationAt`:

1. By the definition of `IsFiniteLocallyConstantEtaleSheaf`, there is an
   étale \(W\to X\) whose image contains the point under \(x\) and over which
   \(F\) is constant with a finite value \(M\). Since \(\mathbf C\) is
   separably closed, \(x\) lifts to \(W\)
   (`Scheme.exists_fac_of_etale_of_isSepClosed`). The fiber product
   \(Q=U\times_X W\) then carries a lift of \(x\) mapping to the given lift
   on \(U\).
2. The private lemma `connectedEtaleRefinement` takes an affine open of
   \(Q\) containing the image of the lift. It is a Noetherian space because
   \(Q\) is locally Noetherian, so the connected component \(C\) of the
   point is open (`isOpen_connectedComponent_of_noetherianSpace`) and
   compact. The open subscheme \(V=C\) is étale over \(X\), connected and
   quasi-compact, and the lift factors through it.
3. \(V\to\operatorname{Spec}\mathbf C\) is smooth and quasi-compact, so the
   hypothesis gives connectedness of \(V(\mathbf C)\).
4. Restriction of \(F\) to \(V\) is restriction of the constant sheaf on
   \(W\) along \(V\to W\), by `restrictionCongr` and `restrictionComp`, and
   `constantPullbackIso` identifies this with the constant sheaf with value
   \(M\) on \(V\).
