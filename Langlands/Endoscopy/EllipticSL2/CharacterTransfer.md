# Testing the auxiliary character identity at fixed stable orbital integrals

Use the elliptic torus in Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37, pp. 74–75, with the squared parameter
explained in `Chi`. The test below is a consequence of `ComparisonCriterion`
and of the image theorems for orbital transfer. The auxiliary convention
comes from `Auxiliary`, following the common pullback in Kaletha, *Covers
of reductive groups and functoriality*, Proposition 4.5.1 and Remark 4.5.2.

Write \(T=E^1\), where \(E=F[\sqrt d]\) is quadratic over a proper
nontrivially normed field of characteristic zero. Fix the absolute value,
normalizing scalar \(L\), pinning scalar \(t\), and regular orbit measures.
`TransfersAuxiliaryCharacters` requires the following equivalence for a
function \(f\) on \(\mathrm{SL}_2(F)\). For every continuous character
\(\rho\) of \(E^\times\), every continuous χ-datum, every continuous
character \(\theta\) of \(T\), and every scalar \(s\) in the classical
formula, the function \(y\mapsto\rho(y)\) transfers from \(f\) in the
auxiliary presentation if and only if
\[
  \theta=(\chi|_T)^{-1}.
\]
Here the auxiliary target is `auxiliaryLift` of the constant function one,
so it transforms under scalars by the inverse of `lambdaOne ρ`.

Assume `LocalClasses d` and \(L^2=\kappa(-1)\). Ordinary transfer to the
constant function one implies this criterion by nonvanishing and
`continuousComparison_iff`. Conversely, if a continuous χ-datum exists,
take \(\rho=\chi\), \(\theta=(\chi|_T)^{-1}\), and \(s=1\). Passing through
the genuine transfer equation gives ordinary transfer to one. The existence
hypothesis here prevents the universal criterion from holding vacuously.
`realChi_isChi` supplies such data over the reals and
`exists_continuousChi_of_totallyDisconnected` supplies them in the p-adic case.

## Preserving the reference integrals

For fixed group and torus Haar measures, additive characters and pinnings,
the following constructions work for every reference group test \(f_0\).

* `exists_realCharacterTransfer_fixed_regular` gives a smooth compactly
  supported real group test satisfying the criterion for every non-norm
  representative and every compatible family of regular orbit measures.
  Compactness of the torus and the constant ambient extension make one a
  smooth torus test. It is inversion invariant, so
  `exists_realTransfer_fixed_regular_iff` realizes it.
* `exists_padicCharacterTransfer_fixed_regular` gives a single
  Schwartz–Bruhat group test with this property simultaneously at a finite
  family of pairwise distinct nonsquare classes. Here one is locally
  constant with compact support on each torus. Apply
  `exists_padicTransfers_fixed_regular_iff` to these inversion invariant
  targets.

In both results the regular elliptic stable integrals and the regular
split orbital integrals agree with those of \(f_0\), in the conventions of
`SameRealRegularIntegrals` and `SameRegularStableIntegrals`, respectively.
The real and p-adic lambda factor square identities give the required
normalization.
