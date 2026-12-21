# The full-group Aubert action on packet summands

AGIKMS, *Local intertwining relations and co-tempered A-packets*, §6.3,
proof of Lemma 6.3.2, compares inductions with their Aubert duals. This
module formulates the step from a comparison on the whole induction to
identifications on the ranges of the injections of its constituents.

`FullAction L dual` is an additive endofunctor on the finite-length
smooth representations of the full point group of `L`, together with
isomorphisms on the packet models of irreducible classes implementing
`dual`. For a connected rational realization, `RationalRealization.fullAction`
uses its finite-length `aubertAction` and `packetModelIso`. The latter
identifies the functor's value with the model of the dual class specified
by `packetModels`. The general statement also allows disconnected groups
when supplied with such an action.

For an Aubert row `X`, the source and target parameters have the same
group index. `FullAction.along` uses this equality to view the functor
as acting from the source group to smooth representations of the target
group. For each residual occurrence of the tempered presentation `q`,
`FullAction.Induces` requires the original induction to be smooth of
finite length and its image to be equivalent to the induction for `p` at
the occurrence specified by `residualEquiv` and the bijection `e₀`.

`FullActionStatement` deduces `InductionImages` for every choice of
counts and splitting on `q`. The part indexed by a summand of the
original occurrence is matched with the dual label at the occurrence
specified by the counts. This implication uses representation spaces in
a universe containing the point groups. It assumes the comparison on
whole inductions and makes no assertion on normalized operators.
