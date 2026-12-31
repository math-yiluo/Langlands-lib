# Stable spectral support of compact source tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 71–73, uses the preservation of instability on restricting the
endoscopic transform to individual connected components in the argument
for Corollary 5.2(b). This module gives a sufficient criterion for that
step with compact representatives and the finite orbital sums of
`SourceFibreRows`.

`SourceStableSpectrum R φ t` singles out the labels **outside** `t`.
Each of their rows factors through the stable test quotient for `R`.
Every regular stable orbital evaluation pulled back to ordinary
Schwartz–Bruhat tests must lie in `pointwiseSpan` of those rows, the
closure of their complex linear span for pointwise convergence on tests.
No finite support in the spectral parameter is required of the limiting
row. These are hypotheses on the proposed spectral coordinates. This
criterion does not establish the spectral expansion for a particular group.

`pointwiseSpan_zero` uses that the functions vanishing at a given test
form a closed set and that vanishing persists under linear combinations.
For `SourceStableSpectrum.support` the forward implication follows by
applying each stable functional to the invariant class of the compact
representative. In the reverse direction, apply `pointwiseSpan_zero`
at that representative to each regular stable orbital evaluation.
The common kernel `sourceStableNull` thus equals `sourceSupported` on `t`.
In particular `zero_on_component` gives pointwise vanishing at any label
outside `t`.

On a window with labels `s` and free height `a`, `nullPiece_sourceWindow`
computes the joint kernel of the sums over rational representatives.
`SourceStableSpectrum.nullPiece` intersects its two support restrictions
to obtain precisely the window on `s ∩ t` at the same height.
`SourceTori.nullCover` applies `SourceTori.partition` and
`SourcePartition.cover` there. It requires membership of the remainder
outside `P` in the target submodule and membership of each singleton
window in `(s ∩ t) ∩ P` in the designated family. This gives the local
cover in `MinimalProducts.Lifted` independently of the global orbital
factorization.
