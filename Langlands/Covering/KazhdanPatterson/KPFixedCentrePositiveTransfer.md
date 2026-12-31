# Positive factors in two local trace comparisons

A complex trace can vanish or have an arbitrary phase. Here the positivity
concerns the multiplier relating the two traces.

* `kpPositiveTrace_of_characterLift` starts with a test on the cover supported
  over regular powers, together with a Schwartz–Bruhat star pullback. Given the
  character lift, the ordinary trace is a strictly positive real multiple of the
  covering trace. Indeed, `kpTrace_of_characterLift` expresses the latter by the
  ordinary trace for a specific Haar measure, multiplied by $|n|^r$ and the
  inverse character lift constant. Both factors are positive. The prescribed
  ordinary Haar measure differs from this one by a positive factor, as accounted
  for by `distribution_smul_measure`.
* `HasKPPositiveTraceRealization` strengthens `HasKPTraceRealization` by requiring
  a positive real scale. `HasKPDetPowerTransfer.positiveFreeTrace` proves this
  property at a place with neither auxiliary restriction under the same local
  transfer, lift and central character hypotheses as `HasKPDetPowerTransfer.freeTrace`.
  The scale is independent of the test, and every indexed trace is preserved
  exactly, even for an infinite family.

For the second assertion, `exists_kpDetPowerTest` replaces a covering test by one
supported on the determinant power preimage while preserving all the relevant
traces. `HasKPDetPowerTransfer.central` supplies matching after rescaling by the
central Haar factor $t$. The support excludes the good regular nonpowers, so
`kpLiftTrace_of_powerMatch` applies. If $N$ is the cardinality of the roots of
unity and $s$ compares the projected Haar measure to the ordinary one, the
covering target trace equals the ordinary trace times
$t^{-1}\,\mathrm{kpMatchedTraceScale}(F,r,n,c,s)\,N^{-1}$.
This number is positive by positivity of the Haar factors, $N$, the character
lift constant and the absolute value of the nonzero degree.
