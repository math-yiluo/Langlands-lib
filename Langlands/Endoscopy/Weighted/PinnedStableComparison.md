# Stable subtraction with covering volumes

This calculation combines the auxiliary averaging and covering measures
with the two Lie identities in the descent of Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §§5.3–5.4 and §6.3. It makes the
effect of unequal normalizations explicit.

`CompactRegular.PinnedExpansion` supplies a pinned standard family at
the original argument and a height-selected `StandardLift` at every
node of the auxiliary tower. Let \(a\) and \(a_n\) be their respective
mean reciprocal covering volumes. Let \(J_n\) be the ordinary Lie
expression at node \(n\), with the standard barred measures. Write
\(S\) for recursive stable subtraction on the tower.

With `C.standard` and `C.nonstandard` and the prime residue characteristic
hypotheses of compact Lie descent, `difference` proves

\[
 \mathrm{endoscopic}-\mathrm{transferred}
   = \sum_q i(q)\, S\big(n\mapsto (a_n-a)J_n\big)(\mathrm{root}(q)).
\]

Here \(q\) runs over the original elliptic lifts and \(i(q)\) is the
coefficient determined by the fixed dual centers. No agreement of the
volumes is used in this formula.

The proof of `standard_stable` applies compact Lie descent at each
node, using the inverse parameter convention in the barred realization.
`stableLiftDescent` uses the proper inner links and the decreasing
dimension of the tower to identify the stable values with the identity
lifts. The root links then express these values on the main diagram.
Reindexing by its lifts preserves the coefficients. Compact Lie descent
on that diagram identifies the resulting sum with the main ordinary
Lie expression.

The actual auxiliary values equal \(a_n J_n\) by `StandardLift.raw`.
Subtraction of two families commutes with \(S\) by induction on tower
dimension. Factoring out the constant \(a\) with `stable_scale` and
using the original transfer expansion gives the displayed difference.
`identity` proves the group equality when the means agree at all
nodes. `identity_of_constant` gives the sufficient condition of one
common index ratio across all twists and nodes. These last two results
are conditional on the stated volume comparisons.
