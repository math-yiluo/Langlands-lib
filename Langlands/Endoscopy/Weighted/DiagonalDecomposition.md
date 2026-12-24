# Decomposition homomorphisms for the marked expansions

Let \(D\) be the original local field with separable closure \(\Omega\).
Choose a diagonal twist \(T\), with prescribed local quotient
\(\pi:\operatorname{Gal}(\Omega/D)\to\Gamma\) and map \(d\) from the deck
group to \(\Gamma\). Let \(F\subset E\) be the function fields of the
quotient and the cover in compatible chart coordinates. Let \(L/F\) be
any Galois extension containing \(E\).

For each marked branch \(s\), the module constructs a continuous
decomposition homomorphism
\[
   \rho_s:\operatorname{Gal}(\Omega/D)\longrightarrow
                 \operatorname{Gal}(L/F).
\]
The composition of \(\rho_s\) with the global deck projection and \(d\)
is \(\pi\) at the twisted branch and the trivial map at the split branch.
`comp_deckProj_localRestriction_other` expresses this for a branch on the
opposite chart while keeping the original global projection.

The embeddings `localBase` of \(F\) into \(D\) and `localCover` of \(E\)
into \(\Omega\) are obtained by composing the Laurent expansions with the
unramified series coordinates. Their compatibility follows from
`map_markedLaurent` and `map_baseEmbed`. On \(E\) the local Galois action
corresponds to `localDeck` by applying `localDeck_spec` to the numerator
and denominator of a fraction.

Since \(L/E\) is separable, `IsSepClosed.lift` extends the specified
embedding of \(E\) to \(L\). Applying `Galois.decompositionHom` to this
extension produces `localRestriction` and its equivariance formula.
Restrict that formula to \(E\) and compare with `localCover_action`.
Injectivity of the embedding and of the deck identification then gives
`deckProj_localRestriction`. Compose with \(d\) and use `comp_localDeck`
for the two outcomes. Finally `deckProj_other` identifies the global
projections used in the two chart coordinates.
