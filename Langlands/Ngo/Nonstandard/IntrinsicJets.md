# Prescribed maps on truncated discs

The local data in the restriction step of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§8.6.6 and 8.8.7 are sections over a truncated local
ring. `MarkedDisc.Target C δ N` packages such data at a finite list of
rational formal discs. Each entry is a morphism over the curve from the
spectrum of $k[[t]]/(t^N)$ along its disc to the coefficient space $C$.
For a field map $\varphi:k\to L$, `MarkedDisc.Realizes u φ s` says that
restricting the global section $s$ to each extended disc of length $N$ gives
the pullback of the specified entry of $u$.

For any system of disc trivializations with common index type,
`target_change` computes the coefficients of the extended target using
naturality of `discEquiv` and of truncated coefficients. The bijection
`jetEquiv` and its agreement with the coefficients of the full arc identify
`Realizes` with equality of those coefficients in `realizes_iff`. The ground
field version uses the identity base scheme. `realizes_change_iff` shows
that extending the field of a parameter along an embedding preserves and
reflects the condition. Its proof compares the coefficients after pullback
and uses injectivity of the embedding.

For a `RationalSectionChart`, `value` is the vector encoding the local data.
When the centres are distinct and the jet map is onto over the finite ground
field, `interpolate` lifts this vector to a ground-field section with the
specified restrictions. For any field extension embedded over $k$ in its
algebraic closure, `realizes_iff_sectionOver` tests the actual restrictions
by the geometric tuple in the extended charts. The proof first identifies
base change of represented sections with scalar extension of vectors by
computing their basis coordinates on pure tensors and sums. It then reads
the geometric arcs in the original charts by `tuple_extendChart`. This last
test requires no surjectivity hypothesis.
