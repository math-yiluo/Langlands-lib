# Proof of the twisted elementary trace formula

`Langlands.Jacquet.twistedElementaryTraceStatement` proves
`Langlands.Jacquet.TwistedElementaryTraceStatement μ ρ hρ K J N M Nbar hN hM hMN t l σ A`
of the module `Langlands.Representation.Jacquet.ElementaryTrace`, for all values of
its parameters. The group and the representation space have independent universes.
The proof adds no hypotheses. Of the statement's hypotheses, it does not use
`σ ^ l = 1`. It uses the hypothesis that `σ` preserves `K` only to form the operator
at level `K`.

## Proof

The proof introduces the hypotheses of the statement and applies
`twistedDistribution_elementaryTest_of_level` of the module
`Langlands.Representation.Jacquet.ElementaryTraceReduction`. The inputs are:

- `l > 0` and `A ^ l = 1`;
- the factorized level;
- the preservation of `J`, `N`, `M` and `Nbar` by `σ`;
- the continuity of `σ`;
- the openness of the support.

That theorem gives the finite dimension of `(V_N)^{K ∩ M}`. It also gives the twisted
trace of the elementary test function as the density times the trace of
`twistedElementaryJacquetAction ρ N M hMN J A hσN hσM hσJ t` on `(V_N)^{J ∩ M}`.

`IsElementaryTraceLevel.comap_eq` says that `J ∩ M = K ∩ M` as subgroups of `M`. With
it, `trace_twistedElementaryJacquetAction_congr` replaces that trace by the trace of
`twistedElementaryJacquetAction ρ N M hMN K A hσN hσM hσK t`. This trace is the one in
the statement.

## Provenance

This is the Jacquet-module form of the twisted analogue of Proposition 4 that
J.-P. Labesse states on the generator component in *Fonctions élémentaires et lemme
fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), §3, p. 523.
Labesse's argument and the different route taken in Lean are described in
`ElementaryTraceReduction.md`.
