# Proof of the ordinary elementary trace formula

`Langlands.Jacquet.elementaryTraceStatement` proves
`Langlands.Jacquet.ElementaryTraceStatement μ ρ hρ K J N M Nbar hN hM hMN t` of the
module `Langlands.Representation.Jacquet.ElementaryTrace`, for all values of its
parameters. The group and the representation space have independent universes. The
proof adds no hypotheses.

## Proof

Let `IsElementaryTraceLevel K J N M Nbar t 1` hold and let the support
`elementarySupport K M t 1` be open. The proof applies
`twistedDistribution_elementaryTest_of_level` of the module
`Langlands.Representation.Jacquet.ElementaryTraceReduction` with the following data:

- the identity automorphism `σ = 1`, which is continuous and preserves `J`, `N`, `M`
  and `Nbar` trivially;
- the identity intertwiner `A = Representation.Equiv.refl ρ`;
- the period `l = 1`, with `A ^ 1 = 1`.

That theorem gives the finite dimension of `(V_N)^{K ∩ M}`. It also gives the
equality of the twisted trace of the elementary test function with the density times
the trace of the twisted elementary Jacquet operator at level `J`.

The underlying endomorphism of `A` is the identity, so `twistedDistribution_one`
turns the twisted trace into `Character.distribution μ ρ hρ`. For the trace,
`trace_twistedElementaryJacquetAction_one` applies with
`IsElementaryTraceLevel.comap_eq`, which says that `J ∩ M = K ∩ M` as subgroups of
`M`. It identifies the trace of the twisted operator at level `J` with the trace of
`elementaryJacquetAction ρ N M hMN K t`. This trace is the one in the statement.

## Provenance

This is the Jacquet-module form of Proposition 4 of J.-P. Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*, Duke Math. J. 61
(1990), §3, p. 522. Labesse's proof and the different route taken in Lean are
described in `ElementaryTraceReduction.md`.
