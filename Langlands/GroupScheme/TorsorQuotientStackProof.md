# Fppf descent for torsors with an equivariant map

`Langlands.GroupScheme.FppfTorsor.quotientStackStatement` proves
`QuotientStackStatement` from `TorsorQuotientRestriction`. For a scheme
\(S\), an affine group scheme \(G/S\) and any \(S\)-scheme \(Z\) with a left
\(G\)-action, the pseudofunctor `QuotientObject.quotient G Z` is a stack
for `Scheme.fppfTopology.over S`.

The proof combines `classifyingStackStatement` with the sheaf condition
for representable functors. The only use of affineness is to obtain
effective descent of the underlying torsor.

## Descent data and arrows

Given a covering sieve on \(X\to S\), take the corresponding sieve \(R\)
on the scheme \(X\). Index a family by all \(V\to X\) in \(R\), regarding
\(V\) as an \(S\)-scheme by composition. `ArrowDescent.sieve_eq` shows that
this family generates the original sieve.

`forgetDatum` forgets the target maps and keeps the underlying torsors
and comparison arrows. `underlying_pullHom` and `underlying_canonical`
check the compatibility with the prescribed comparison isomorphisms,
including the transports along equations between composites. In each
fibre a quotient arrow is determined by its underlying torsor arrow.

To prove `map_bijective`, apply `ArrowDescent.map_bijective` to the
underlying compatible family. The resulting global torsor isomorphism
respects the two maps to \(Z_X\) because this holds locally. Indeed,
after projection to \(Z\), restricting a target map amounts to precomposing
with the projection of the restricted torsor (`value_pull`). The two maps
already agree on the coordinate in \(X\). The separatedness of the
representable sheaf on the sieve pulled back to the source torsor then
gives the desired equality (`value_ext`).

## Effectiveness

For a quotient descent datum \(D\), `effective` first descends its
underlying datum to a torsor \(P\) over \(X\) with compatible isomorphisms
\(e_V:P_V\simeq D_V.P\). For a point \(p:V\to P\) over \(X\) with
\(V\to X\) in \(R\), regard \(p\) as a section of \(P_V\), apply \(e_V\)
and evaluate the given local target map. The resulting point of \(Z\)
over \(S\) determines a point of \(Z_X\) over \(X\). This is `evaluate`.
It is equivariant by the action formulas for the two base changes and
equivariance of both local arrows (`evaluate_smul`).

`overlap` uses the commutative square for \(e\) and compatibility of the
transitions in \(D\) with the maps to \(Z\). For \(W\to V\) over \(X\),
`evaluate_refine` applies this square to the overlap given by \(W\to V\)
and the identity on \(W\). The canonical comparison preserves projection
to \(P\) by `Stack.canonical_proj`. Thus a point of \(P\) over \(W\) can be
evaluated using its lift to \(P_V\) with the specified coordinate in \(V\).
This gives naturality under refinement.

`glue` applies the sheaf condition for \(Z_X\) to these evaluations on the
sieve pulled back to \(P\), producing \(m:P\to Z_X\). To check equivariance
on any test, `glue_equivariant` restricts to its pulled-back covering sieve
and uses `evaluate_smul` and separatedness. Finally `recover` uses the
test \(P_V\to V\) and its identity map as the lift in `evaluate_refine`.
It follows that the restriction of \(m\) agrees with the entire local map
transported by \(e_V\). Hence `isoOfCompatible` lifts the comparisons to an
isomorphism of quotient descent data. Together with the arrow bijection
this proves that the descent functor is an equivalence for each covering
sieve on the full site.
